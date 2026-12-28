#include <ebmc/ebmc_error.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/expressions/Operator.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>

#include "slang_clock.h"

#include <fstream>
#include <functional>

namespace slang_to_ebmc
{
namespace
{
const ValueSymbol *named_value(const Expression *expr)
{
  if(!expr || expr->kind != ExpressionKind::NamedValue)
    return nullptr;
  return &expr->as<NamedValueExpression>().symbol;
}

bool has_active_definition(const Symbol &symbol, std::string_view expected)
{
  const auto *definition = symbol.getSyntax();
  if(!definition)
    return false;
  const auto parsed = syntax::SyntaxTree::fromText(expected);
  const auto &root = parsed->root();
  if(root.kind == syntax::SyntaxKind::CompilationUnit)
  {
    const auto &unit = root.as<syntax::CompilationUnitSyntax>();
    return unit.members.size() == 1 &&
           definition->isEquivalentTo(*unit.members[0]);
  }
  return definition->isEquivalentTo(root);
}

// Compare the complete active syntax, excluding comments and inactive
// preprocessor branches. Every delay or stateful statement is significant.
constexpr auto rst_sync_v1 =
  R"sv(module RstSync(input clk_i, input rstn_i, input clk_en, input te,
               output clk_o, output rstn_o);
  localparam RST_DELAY = 2;
  localparam CLK_DELAY = 2;
  logic [RST_DELAY + CLK_DELAY - 1 : 0] rst_delay_reg;
  always_ff @(posedge clk_i or negedge rstn_i) begin
    if (~rstn_i)
      rst_delay_reg <= '0;
    else
      rst_delay_reg <= {rst_delay_reg[RST_DELAY + CLK_DELAY - 2 : 0], 1'b1};
  end
  assign rstn_o = rst_delay_reg[RST_DELAY - 1];
  logic clk_en_int;
  assign clk_en_int = clk_en & rst_delay_reg[CLK_DELAY + RST_DELAY - 1];
  ClockGate icg(.clk_i(clk_i), .enable(clk_en_int), .te(te), .clk_o(clk_o));
endmodule)sv";

constexpr auto clock_gate_v1 =
  R"sv(module ClockGate(input clk_i, input enable, input te, output clk_o);
  logic en_latch;
  always_latch begin
    if (!clk_i) begin
      en_latch = enable | te;
    end
  end
  assign clk_o = en_latch & clk_i;
endmodule)sv";

const AssignmentExpression *
reset_assignment(const Statement &statement, const ValueSymbol &target)
{
  if(const auto *block = statement.as_if<BlockStatement>())
    return reset_assignment(block->body, target);
  if(const auto *list = statement.as_if<StatementList>())
  {
    const AssignmentExpression *found = nullptr;
    for(const auto *child : list->list)
    {
      const auto *next = reset_assignment(*child, target);
      if(next && found)
        return nullptr;
      if(next)
        found = next;
    }
    return found;
  }
  if(const auto *expr = statement.as_if<ExpressionStatement>())
    if(const auto *assignment = expr->expr.as_if<AssignmentExpression>();
       assignment && assignment->isNonBlocking() &&
       named_value(&assignment->left()) == &target)
      return assignment;
  return nullptr;
}

} // namespace

const SignalEventControl *clock_passt::first_event(const TimedStatement &timed)
{
  if(const auto *list = timed.timing.as_if<EventListControl>())
    return list->events.empty()
             ? nullptr
             : list->events.front()->as_if<SignalEventControl>();
  return timed.timing.as_if<SignalEventControl>();
}

std::optional<gate_resett>
clock_passt::match_async_reset(const TimedStatement &timed)
{
  const auto *list = timed.timing.as_if<EventListControl>();
  if(!list || list->events.size() != 2)
    return {};
  const auto *event = list->events[1]->as_if<SignalEventControl>();
  if(
    !event ||
    (event->edge != EdgeKind::PosEdge && event->edge != EdgeKind::NegEdge) ||
    event->iffCondition || event->expr.kind != ExpressionKind::NamedValue ||
    !event->expr.type->isIntegral() || event->expr.type->getBitWidth() != 1)
    return {};
  const auto *signal = &event->expr.as<NamedValueExpression>().symbol;
  const Statement *body = &timed.stmt;
  while(const auto *block = body->as_if<BlockStatement>())
    body = &block->body;
  const auto *condition = body->as_if<ConditionalStatement>();
  if(
    !condition || condition->conditions.size() != 1 ||
    condition->conditions[0].pattern)
    return {};

  const bool active_low = event->edge == EdgeKind::NegEdge;
  const Expression *test = &*condition->conditions[0].expr;
  if(active_low)
  {
    const auto *negation = test->as_if<UnaryExpression>();
    if(!negation || negation->op != UnaryOperator::LogicalNot)
      return {};
    test = &negation->operand();
  }
  if(
    test->kind != ExpressionKind::NamedValue ||
    test->getSymbolReference() != signal)
    return {};
  return gate_resett{signal, condition, active_low};
}

std::string clock_passt::connected_signal(std::string id) const
{
  std::set<std::string> seen;
  while(gate_connections.count(id))
  {
    if(!seen.insert(id).second)
      throw ebmc_errort{}.with_exit_code(2)
        << "cycle in clock gate contract port bindings";
    id = gate_connections.at(id);
  }
  return id;
}

std::string clock_passt::clock_gate_enable(const std::string &output) const
{
  const auto &gate = *clock_gate;
  if(output == gate.output)
    return gate.enable;
  const auto branch = gate.branches.find(output);
  return branch == gate.branches.end() ? std::string{} : branch->second.enable;
}

std::string clock_passt::gated_clock_enable(const Expression &expression) const
{
  if(!clock_gate)
    return {};
  const auto *signal = scalar_clock_signal(&expression);
  const auto *source = signal ? clock_source(*signal) : nullptr;
  return source ? clock_gate_enable(name(*source)) : std::string{};
}

const Expression *
clock_passt::clock_gate_value_source(const ValueSymbol &value) const
{
  const auto &gate = *clock_gate;
  const auto drivers = am.getDrivers(value);
  const auto id = name(value);
  if(const auto input = gate.input_values.find(id);
     input != gate.input_values.end())
  {
    // Use the actual connection from this occurrence. Slang may analyze the
    // module body through an identical canonical occurrence, so also exclude
    // any internal driver recorded there.
    auto only_port_driver = [](const auto &drivers)
    {
      return std::all_of(
        drivers.begin(),
        drivers.end(),
        [](const auto *driver) { return driver->isInputPort(); });
    };
    if(!only_port_driver(drivers))
      return nullptr;
    const auto *scope = value.getParentScope();
    const auto *body =
      scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
    const auto *canonical = body && body->parentInstance
                              ? body->parentInstance->getCanonicalBody()
                              : nullptr;
    if(canonical)
    {
      const auto *same = canonical->find(value.name);
      const auto *same_value = same ? same->as_if<ValueSymbol>() : nullptr;
      if(!same_value || !only_port_driver(am.getDrivers(*same_value)))
        return nullptr;
    }
    return input->second;
  }
  if(drivers.size() != 1)
    return nullptr;
  if(value.kind == SymbolKind::Net && value.getInitializer())
    return value.getInitializer();
  const auto *assign =
    drivers.front()->containingSymbol->as_if<ContinuousAssignSymbol>();
  if(!assign || assign->getDelay())
    return nullptr;
  const auto *assignment =
    assign->getAssignment().as_if<AssignmentExpression>();
  return assignment && named_value(&assignment->left()) == &value
           ? &assignment->right()
           : nullptr;
}

const ProceduralBlockSymbol *
clock_passt::clock_gate_register_driver(const ValueSymbol &value) const
{
  if(value.kind != SymbolKind::Variable)
    return nullptr;
  if(const auto *initial = value.getInitializer())
  {
    EvalContext context(value);
    const auto constant = initial->eval(context);
    if(!constant.isInteger() || constant.integer().hasUnknown())
      return nullptr;
  }
  const ProceduralBlockSymbol *process = nullptr;
  for(const auto *driver : am.getDrivers(value))
  {
    if(
      value.getInitializer() &&
      driver->flags.has(analysis::DriverFlags::Initializer))
      continue;
    const auto *next = driver->containingSymbol->as_if<ProceduralBlockSymbol>();
    if(!next || (process && next != process))
      return nullptr;
    process = next;
  }
  if(
    !process || (process->procedureKind != ProceduralBlockKind::Always &&
                 process->procedureKind != ProceduralBlockKind::AlwaysFF))
    return nullptr;
  const auto *timed = process->getBody().as_if<TimedStatement>();
  const auto *clock = timed ? first_event(*timed) : nullptr;
  const auto *clock_signal = clock ? named_value(&clock->expr) : nullptr;
  if(!clock_signal || clock->edge != EdgeKind::PosEdge || clock->iffCondition)
    return nullptr;
  const auto resolved = connected_signal(name(*clock_signal));
  if(resolved != clock_gate->clock && clock_gate_enable(resolved).empty())
    return nullptr;

  bool has_assignment = false;
  bool all_nonblocking = true;
  timed->stmt.visit(makeVisitor(
    [&](auto &visitor, const AssignmentExpression &assignment)
    {
      if(assignment.left().getSymbolReference() == &value)
      {
        has_assignment = true;
        all_nonblocking &=
          assignment.isNonBlocking() && !assignment.timingControl;
      }
      visitor.visitDefault(assignment);
    },
    [&](auto &visitor, const UnaryExpression &unary)
    {
      if(
        OpInfo::isLValue(unary.op) &&
        unary.operand().getSymbolReference() == &value)
        all_nonblocking = false;
      visitor.visitDefault(unary);
    }));
  return has_assignment && all_nonblocking ? process : nullptr;
}

std::optional<clock_passt::clock_gate_resett>
clock_passt::clock_gate_reset_source(
  const gate_resett &reset,
  bool allow_independent) const
{
  const auto &gate = *clock_gate;
  auto is_bit = [](const Type &type)
  { return type.isIntegral() && type.getBitWidth() == 1; };
  std::set<const ValueSymbol *> seen;
  const auto *signal = reset.signal;
  bool active_low = reset.active_low;
  while(is_bit(signal->getType()) && seen.insert(signal).second)
  {
    const auto id = name(*signal);
    if(id == gate.reset_n)
      return active_low ? std::optional{clock_gate_resett::External}
                        : std::nullopt;
    if(id == gate.reset)
      return active_low ? std::nullopt
                        : std::optional{clock_gate_resett::Synchronized};

    if(auto output = gate.output_sources.find(id);
       output != gate.output_sources.end())
    {
      if(!output->second || am.getDrivers(*signal).size() != 1)
        return {};
      signal = output->second;
      continue;
    }

    const Expression *source = clock_gate_value_source(*signal);
    if(!source || !is_bit(*source->type))
      return {};
    // Only a one-bit inverter is transparent to the timing proof. Its
    // output edge corresponds to the opposite edge at the actual source.
    while(const auto *negation = source->as_if<UnaryExpression>())
    {
      if(
        (negation->op != UnaryOperator::BitwiseNot &&
         negation->op != UnaryOperator::LogicalNot) ||
        !is_bit(*negation->operand().type))
        return {};
      active_low = !active_low;
      source = &negation->operand();
    }
    if(const auto *alias = named_value(source))
    {
      signal = alias;
      continue;
    }
    if(!active_low && allow_independent && certifies_clock_gate_reset(*signal))
      return clock_gate_resett::Independent;
    return {};
  }
  return {};
}

bool clock_passt::certifies_clock_gate_reset(const ValueSymbol &reset) const
{
  const auto &gate = *clock_gate;
  std::set<const ValueSymbol *> active;
  auto dereference =
    [&](auto &&self, const ValueSymbol &value) -> const Expression *
  {
    if(!active.insert(&value).second)
      return nullptr;
    const Expression *expr = nullptr;
    if(auto output = gate.output_sources.find(name(value));
       output != gate.output_sources.end())
    {
      if(output->second && am.getDrivers(value).size() == 1)
        expr = self(self, *output->second);
    }
    else if(const auto *source = clock_gate_value_source(value))
    {
      const auto *alias = named_value(source);
      expr = alias ? self(self, *alias) : source;
    }
    active.erase(&value);
    return expr;
  };
  const auto *mux = dereference(dereference, reset);
  const auto *select = mux ? mux->as_if<ConditionalExpression>() : nullptr;
  if(!select || select->conditions.size() != 1 || select->conditions[0].pattern)
    return false;
  const auto *te = named_value(&*select->conditions[0].expr);
  const auto *invert = select->left().as_if<UnaryExpression>();
  const auto *rst_n = invert ? named_value(&invert->operand()) : nullptr;
  if(
    !te || connected_signal(name(*te)) != gate.test || !rst_n ||
    invert->op != UnaryOperator::BitwiseNot ||
    connected_signal(name(*rst_n)) != gate.reset_n)
    return false;
  const auto *active_or = select->right().as_if<BinaryExpression>();
  if(!active_or || active_or->op != BinaryOperator::BinaryOr)
    return false;

  auto producer_reset_bit = [&](const Expression &term) -> std::optional<bool>
  {
    const auto *net = named_value(&term);
    const auto *expr = net ? dereference(dereference, *net) : &term;
    const auto *select =
      expr ? expr->as_if<ElementSelectExpression>() : nullptr;
    const auto *reg = select ? named_value(&select->value()) : nullptr;
    const auto *proc = reg ? clock_gate_register_driver(*reg) : nullptr;
    if(!proc || !reg->getType().isIntegral())
      return {};
    const auto &timed = proc->getBody().as<TimedStatement>();
    if(gated_clock_enable(first_event(timed)->expr) != gate.enable)
      return {};
    const auto async = match_async_reset(timed);
    if(
      !async ||
      clock_gate_reset_source(*async, false) != clock_gate_resett::Synchronized)
      return {};
    const auto *assign = reset_assignment(async->body->ifTrue, *reg);
    if(!assign)
      return {};
    unsigned normal_writes = 0;
    if(async->body->ifFalse)
      async->body->ifFalse->visit(makeVisitor(
        [&](auto &visitor, const AssignmentExpression &assignment)
        {
          if(assignment.left().getSymbolReference() == reg)
            ++normal_writes;
          visitor.visitDefault(assignment);
        }));
    if(normal_writes > 1)
      return {};
    EvalContext context(*proc);
    const auto selected = select->selector().eval(context);
    const auto constant = assign->right().eval(context);
    const auto index =
      selected.isInteger() ? selected.integer().as<int32_t>() : std::nullopt;
    const auto range = reg->getType().getFixedRange();
    if(
      !index || !range.containsPoint(*index) || !constant.isInteger() ||
      constant.integer().hasUnknown() ||
      constant.integer().getBitWidth() != reg->getType().getBitWidth())
      return {};
    return bool(constant.integer()[range.translateIndex(*index)]);
  };

  // Both inputs change only with an NBA on the RstSync parent or with its
  // proved asynchronous reset. At a boundary with both events, the shared
  // reset must leave the OR asserted so that a short assertion cannot be lost.
  const auto left = producer_reset_bit(active_or->left());
  const auto right = producer_reset_bit(active_or->right());
  return left && right && (*left || *right);
}

void clock_passt::verify_clock_gate_enable(const Expression &enable) const
{
  const auto &gate = *clock_gate;
  std::set<const ValueSymbol *> visiting, checked;
  std::function<void(const Expression &)> expression;
  std::function<void(const ValueSymbol &)> signal;
  signal = [&](const ValueSymbol &value)
  {
    if(
      checked.count(&value) || value.kind == SymbolKind::Parameter ||
      value.kind == SymbolKind::EnumValue)
      return;
    auto id = name(value);
    auto established = connected_signal(id);
    if(established == gate.test || established == gate.reset_n)
      return;
    if(established == gate.clock || !clock_gate_enable(established).empty())
      ctx.gap(
        value.location,
        "clock gate contract does not support clock data in enable");
    if(!visiting.insert(&value).second)
      ctx.gap(
        value.location,
        "clock gate contract found an enable computation cycle");
    if(auto output = gate.output_sources.find(id);
       output != gate.output_sources.end())
    {
      if(!output->second || am.getDrivers(value).size() != 1)
        ctx.gap(
          value.location,
          "clock gate contract cannot resolve a unique enable driver");
      signal(*output->second);
    }
    else if(const auto *source = clock_gate_value_source(value))
      expression(*source);
    else
    {
      const auto *process = clock_gate_register_driver(value);
      if(!process)
        ctx.gap(
          value.location,
          "clock gate contract cannot prove a sampled enable driver");
      const auto &timed = process->getBody().as<TimedStatement>();
      if(timed.timing.kind == TimingControlKind::EventList)
      {
        const auto reset = match_async_reset(timed);
        if(!reset || !clock_gate_reset_source(*reset, true))
          ctx.gap(
            value.location,
            "clock gate contract cannot prove enable reset timing");
      }
    }
    visiting.erase(&value);
    checked.insert(&value);
  };
  expression = [&](const Expression &expr)
  {
    if(has_effect(expr, false))
      ctx.gap(
        expr.sourceRange.start(),
        "clock gate contract requires a side-effect-free enable");
    expr.visit(makeVisitor(
      [&](auto &, const CallExpression &call)
      {
        ctx.gap(
          call.sourceRange.start(),
          "clock gate contract does not support a call in enable");
      }));
    expr.visitSymbolReferences(
      [&](const Expression &at, const Symbol &symbol)
      {
        if(const auto *value = symbol.as_if<ValueSymbol>())
          signal(*value);
        else
          ctx.gap(
            at.sourceRange.start(),
            "clock gate contract cannot prove an enable reference");
      });
  };
  expression(enable);
}

void clock_passt::load_clock_gate(
  const std::string &path,
  const InstanceSymbol &top)
{
  auto reject = [&](const std::string &why)
  {
    throw ebmc_errort{}.with_exit_code(2)
      << (path + ": clock gate contract: " + why);
  };
  std::ifstream in(path);
  std::string version, env1, env2, sync_key, mux_key, test, reset_n, clock,
    sync_path, mux, extra;
  // Older contracts may qualify the format version with a project prefix.
  if(
    !(in >> version >> env1 >> test >> env2 >> reset_n >> clock >> sync_key >>
      sync_path >> mux_key >> mux) ||
    (version != "w4-env1-env2.v1" && !version.ends_with("-w4-env1-env2.v1")) ||
    env1 != "ENV1" || env2 != "ENV2" ||
    sync_key != "RstSync" || mux_key != "reset-mux")
    reject(
      "expected w4-env1-env2.v1, ENV1, ENV2, RstSync and reset-mux "
      "bindings");

  std::map<std::string, const InstanceSymbol *> listed;
  while(in >> extra)
  {
    std::string instance;
    if(extra != "ClockGate" || !(in >> instance))
      reject("expected ClockGate and its elaborated instance path");
    if(!listed.emplace(instance, nullptr).second)
      reject("duplicate ClockGate instance " + instance);
  }

  auto prefix = id2string(ctx.root) + ".";
  clock_gatet gate;
  gate.clock = prefix + clock;
  gate.reset_n = prefix + reset_n;
  gate.test = prefix + test;
  gate.reset = prefix + mux;
  auto is_input = [&](const std::string &id)
  {
    for(const auto *p : top.body.getPortList())
      if(
        p->kind == SymbolKind::Port &&
        p->as<PortSymbol>().direction == ArgumentDirection::In &&
        p->as<PortSymbol>().internalSymbol &&
        name(*p->as<PortSymbol>().internalSymbol) == id &&
        p->as<PortSymbol>().getType().isIntegral() &&
        p->as<PortSymbol>().getType().getBitWidth() == 1)
        return true;
    return false;
  };
  if(
    !is_input(gate.clock) || !is_input(gate.reset_n) || !is_input(gate.test) ||
    gate.clock == gate.reset_n || gate.clock == gate.test ||
    gate.reset_n == gate.test)
    reject("ENV1 and ENV2 must bind three distinct scalar top inputs");

  std::vector<const InstanceSymbol *> instances;
  top.body.visit(makeVisitor(
    [&](auto &visitor, const InstanceSymbol &instance)
    {
      instances.push_back(&instance);
      visitor.visitDefault(instance);
    },
    [&](auto &, const VariableSymbol &v) { gate.signals.emplace(name(v), &v); },
    [&](auto &, const NetSymbol &v) { gate.signals.emplace(name(v), &v); }));

  for(const auto *instance : instances)
  {
    if(instance->getHierarchicalPath() == sync_path)
      gate.sync = instance;
    if(auto found = listed.find(instance->getHierarchicalPath());
       found != listed.end())
      found->second = instance;
    for(const auto *connection : instance->getPortConnections())
    {
      const auto *p = connection->port.as_if<PortSymbol>();
      const auto *value = port_expression(*connection);
      const auto *actual = named_value(value);
      const auto *internal = p && p->internalSymbol
                               ? p->internalSymbol->as_if<ValueSymbol>()
                               : nullptr;
      if(internal && value)
      {
        if(p->direction == ArgumentDirection::In)
          gate.input_values.emplace(name(*p->internalSymbol), value);
        else if(p->direction == ArgumentDirection::Out && actual)
        {
          auto [it, unique] =
            gate.output_sources.emplace(name(*actual), internal);
          if(!unique)
            it->second = nullptr;
        }
      }
      if(
        p && actual && p->internalSymbol &&
        (p->direction == ArgumentDirection::In ||
         p->direction == ArgumentDirection::Out) &&
        p->getType().isIntegral() && p->getType().getBitWidth() == 1 &&
        actual->getType().isIntegral() && actual->getType().getBitWidth() == 1)
        gate_connections.emplace(name(*p->internalSymbol), name(*actual));
    }
  }
  if(!gate.sync)
    reject("unbound RstSync instance " + sync_path);
  if(!has_active_definition(gate.sync->getDefinition(), rst_sync_v1))
    ctx.gap(
      gate.sync->location,
      "clock gate contract requires the v1 RstSync body");
  const auto *icg = gate.sync->body.find("icg");
  if(
    !icg || icg->kind != SymbolKind::Instance ||
    !has_active_definition(
      icg->as<InstanceSymbol>().getDefinition(), clock_gate_v1))
    ctx.gap(
      gate.sync->location,
      "clock gate contract requires the v1 low-phase ClockGate body");

  for(const auto *connection : gate.sync->getPortConnections())
  {
    const auto &p = connection->port.as<PortSymbol>();
    gate.ports.emplace(std::string(p.name), name(*p.internalSymbol));
    if(p.name == "clk_en")
    {
      const auto *value = port_expression(*connection);
      EvalContext context(*gate.sync);
      if(!value || !value->eval(context).isTrue())
        ctx.gap(p.location, "clock gate contract requires RstSync.clk_en = 1");
    }
  }
  auto port = [&](const char *key)
  { return connected_signal(gate.ports.at(key)); };
  if(
    port("clk_i") != gate.clock || port("rstn_i") != gate.reset_n ||
    port("te") != gate.test)
    ctx.gap(
      gate.sync->location,
      "clock gate contract ENV1/ENV2 port binding mismatch");

  auto driven_net = [&](const char *key)
  {
    auto id = port(key);
    const auto signal = gate.signals.find(id);
    if(
      id == gate.ports.at(key) || signal == gate.signals.end() ||
      signal->second->kind != SymbolKind::Net ||
      signal->second->getInitializer() ||
      am.getDrivers(*signal->second).size() != 1)
      ctx.gap(
        gate.sync->location,
        "clock gate contract requires a single driven RstSync output " +
          std::string(key));
    return id;
  };
  gate.output = driven_net("clk_o");
  const auto synchronized_reset_n = driven_net("rstn_o");
  gate.enable = name(*gate.sync) + ".__clock_gate_enable";
  const auto reset = gate.signals.find(gate.reset);
  if(reset == gate.signals.end())
    reject("unbound reset mux " + mux);
  const auto *init = reset->second->getInitializer();
  const auto *invert = init ? init->as_if<UnaryExpression>() : nullptr;
  const auto *select =
    invert ? invert->operand().as_if<ConditionalExpression>() : nullptr;
  auto is_bound = [&](const Expression *expr, const std::string &id)
  {
    const auto *signal = named_value(expr);
    return signal && connected_signal(name(*signal)) == id;
  };
  if(
    reset->second->kind != SymbolKind::Net || !invert ||
    invert->op != UnaryOperator::BitwiseNot || !select ||
    select->conditions.size() != 1 || select->conditions[0].pattern ||
    !is_bound(&*select->conditions[0].expr, gate.test) ||
    !is_bound(&select->left(), gate.reset_n) ||
    !is_bound(&select->right(), synchronized_reset_n) ||
    am.getDrivers(*reset->second).size() > 1)
    ctx.gap(
      reset->second->location,
      "clock gate contract ENV1 reset mux binding mismatch");

  for(const auto &[path, instance] : listed)
  {
    if(!instance)
      reject("unbound ClockGate instance " + path);
    if(
      instance == &icg->as<InstanceSymbol>() ||
      !has_active_definition(instance->getDefinition(), clock_gate_v1))
      ctx.gap(
        instance->location,
        "clock gate contract requires an independent v1 low-phase "
        "ClockGate body");
    auto binding = [&](std::string_view key) -> const ValueSymbol &
    {
      const auto *symbol = instance->body.find(key);
      if(!symbol || !symbol->as_if<ValueSymbol>())
        ctx.gap(
          instance->location,
          "clock gate contract requires port " + std::string(key));
      return symbol->as<ValueSymbol>();
    };
    auto input = connected_signal(name(binding("clk_i")));
    auto output = connected_signal(name(binding("clk_o")));
    const auto sink = gate.signals.find(output);
    if(connected_signal(name(binding("te"))) != gate.test)
      ctx.gap(
        instance->location, "clock gate contract ClockGate.te must bind ENV1");
    if(
      output == name(binding("clk_o")) || output == gate.output ||
      output == gate.clock || output == gate.reset || output == gate.reset_n ||
      output == gate.test || sink == gate.signals.end() ||
      sink->second->kind != SymbolKind::Net || sink->second->getInitializer() ||
      am.getDrivers(*sink->second).size() != 1)
      ctx.gap(
        instance->location,
        "clock gate contract requires a single driven ClockGate output");
    auto enable = name(*instance) + ".__clock_gate_enable";
    if(!gate.branches
          .emplace(output, clock_gate_brancht{instance, input, enable})
          .second)
      ctx.gap(
        instance->location,
        "clock gate contract ClockGate output is already bound");
  }
  for(const auto &[output, branch] : gate.branches)
  {
    std::set<std::string> visited{output};
    auto parent = branch.input;
    while(parent != gate.clock && parent != gate.output)
    {
      auto found = gate.branches.find(parent);
      if(found == gate.branches.end() || !visited.insert(parent).second)
        ctx.gap(
          branch.instance->location,
          "clock gate contract ClockGate input is outside the root domain or "
          "forms a cycle");
      parent = found->second.input;
    }
  }
  for(const auto &id : {gate.clock, gate.test, gate.reset_n})
  {
    const auto found = gate.signals.find(id);
    if(
      found == gate.signals.end() ||
      clock_source(*found->second, found->second->location) != found->second)
      reject("clock, test and reset must be primary inputs");
  }
  master = gate.signals.at(gate.clock);
  clock_gate = std::move(gate);
  for(const auto &[output, branch] : clock_gate->branches)
  {
    auto input = clock_gate->input_values.find(
      name(*branch.instance->body.find("enable")));
    if(input == clock_gate->input_values.end())
      ctx.gap(
        branch.instance->location,
        "clock gate contract requires a connected ClockGate.enable");
    verify_clock_gate_enable(*input->second);
  }
}

clock_passt::clock_passt(
  lowering_contextt &ctx,
  analysis::AnalysisManager &am,
  const InstanceSymbol &top,
  const cmdlinet &cmd,
  verilog_elaborationt &result)
  : clock_linkst(am, top), ctx(ctx)
{
  if(cmd.isset("clock-gate-contract"))
  {
    load_clock_gate(cmd.get_value("clock-gate-contract"), top);
    const auto &gate = *clock_gate;
    result.clock_gate = clock_gate_environmentt{
      gate.test,
      gate.reset_n,
      gate.reset_n + "$ENV2_due",
      cmd.isset("clock-gate-start-reset")};
  }
}

const Symbol *clock_passt::process_clock(const TimedStatement &timed) const
{
  const auto *edge = first_event(timed);
  if(edge && !gated_clock_enable(edge->expr).empty())
    return master; // gated_statement checks polarity, reset and ownership.
  if(const auto reset = async_reset(timed))
  {
    if(!reset->governed)
      ctx.timing_gap(
        timed.timing.sourceRange.start(),
        "asynchronous reset process with updates outside its reset test");
    if(!clock_gate)
      for(const auto *signal : reset->resets)
        if(!clock_source(signal->as<ValueSymbol>()))
          ctx.timing_gap(
            signal->location,
            "derived asynchronous reset " + signal->getHierarchicalPath());
    return canonical(reset->clock);
  }
  if(const auto *clock = process_edge(timed.timing))
    return canonical(clock);
  ctx.timing_gap(
    timed.timing.sourceRange.start(),
    "multiple clock domains or unrecognized asynchronous reset");
}

} // namespace slang_to_ebmc
