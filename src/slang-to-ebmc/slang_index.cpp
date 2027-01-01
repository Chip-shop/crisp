#include "slang_clock.h"
#include "slang_context.h"

#include <slang/ast/EvalContext.h>

#include <cctype>

namespace slang_to_ebmc
{
bool indexed_designt::gated(const TimingControl &timing) const
{
  const auto *block = clocking_reference(timing);
  return gates.clocks.contains(
    process_edge(block ? block->getEvent() : timing));
}

const Symbol *indexed_designt::canonical(const Symbol *signal) const
{
  if(gates.clocks.contains(signal))
    return nullptr;
  return clocks ? clocks->canonical(signal) : signal;
}

// A modport clock and a local input can refer to the same top-level port.
bool indexed_designt::same_clock(const Symbol *a, const Symbol *b) const
{
  if(a == b)
    return a != nullptr;
  const auto first = input_origins.find(a), second = input_origins.find(b);
  return first != input_origins.end() && second != input_origins.end() &&
         first->second == second->second;
}

// Record undriven top-level integral input ports (without default values).
// A four-state top-level input is free in both front ends, whereas a port
// driven inside the design (relaxed port coercion) or defaulted is not.
void indexed_designt::index_top_inputs(const InstanceSymbol &top)
{
  for(const auto *p : top.body.getPortList())
  {
    const auto *port = p->as_if<PortSymbol>();
    const auto *val = port && port->internalSymbol
                        ? port->internalSymbol->as_if<ValueSymbol>()
                        : nullptr;
    if(
      port && port->direction == ArgumentDirection::In &&
      !port->getInternalExpr() && !port->getInitializer() && val &&
      !val->getInitializer() && port->getType().isIntegral())
      top_inputs.insert(val);
  }
  if(top_inputs.empty())
    return;

  std::map<const Symbol *, const Symbol *> parent_input;
  const auto mark_refs = [&](const Expression &expr)
  {
    expr.visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n) { driven.insert(&n.symbol); },
      [&](auto &, const HierarchicalValueExpression &h)
      { driven.insert(&h.symbol); }));
  };
  top.visit(makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &block)
    {
      if(!block.isUninstantiated)
        v.visitDefault(block);
    },
    [&](auto &v, const InstanceSymbol &instance)
    {
      for(const auto *c : instance.getPortConnections())
      {
        const auto *e = c->getExpression();
        const auto *port = c->port.as_if<PortSymbol>();
        if(!e)
          continue;
        const bool in = port && port->direction == ArgumentDirection::In;
        if(in && port->internalSymbol)
        {
          if(
            const auto *n =
              e->unwrapImplicitConversions().as_if<NamedValueExpression>())
            parent_input[port->internalSymbol] = &n->symbol;
        }
        if(!in)
          mark_refs(*e);
      }
      v.visitDefault(instance);
    },
    [&](auto &v, const PrimitiveInstanceSymbol &primitive)
    {
      for(const auto *e : primitive.getPortConnections())
        if(e)
          mark_refs(*e);
      v.visitDefault(primitive);
    },
    [&](auto &v, const AssignmentExpression &a)
    {
      mark_refs(a.left());
      v.visitDefault(a);
    },
    [&](auto &v, const UnaryExpression &u)
    {
      using U = UnaryOperator;
      if(
        u.op == U::Preincrement || u.op == U::Postincrement ||
        u.op == U::Predecrement || u.op == U::Postdecrement)
        mark_refs(u.operand());
      v.visitDefault(u);
    }));

  // Propagate internal drivers on coerced child input ports back to top inputs.
  std::vector<const Symbol *> work(driven.begin(), driven.end());
  while(!work.empty())
  {
    const Symbol *s = work.back();
    work.pop_back();
    if(auto it = parent_input.find(s);
       it != parent_input.end() && driven.insert(it->second).second)
      work.push_back(it->second);
  }
  for(const Symbol *s : driven)
    top_inputs.erase(s);
}

// --reset takes any expression. Only top.name, !top.name and ~top.name
// identify one input and its level in the first frame.
void indexed_designt::index_reset(const InstanceSymbol &top, std::string text)
{
  std::erase_if(text, [](unsigned char c) { return std::isspace(c) != 0; });
  const bool low = text.starts_with('!') || text.starts_with('~');
  const auto name = std::string_view{text}.substr(low);
  const auto dot = top.name.size();
  if(name.size() <= dot || !name.starts_with(top.name) || name[dot] != '.')
    return;
  const auto *found = top.body.findPort(name.substr(dot + 1));
  const auto *port = found ? found->as_if<PortSymbol>() : nullptr;
  if(
    !port || !top_inputs.contains(port->internalSymbol) ||
    port->internalSymbol->name != port->name ||
    port->getType().getBitWidth() != 1)
    return;
  reset_levels.emplace(port->internalSymbol, !low);
}

// Inspect even short-circuited operands before evaluating the expression.
std::optional<bool> indexed_designt::reset_value(
  const Expression &expr,
  const Scope &scope,
  std::set<irep_idt> &ports) const
{
  if(reset_levels.empty())
    return {};
  EvalContext eval(ASTContext(scope, LookupLocation::max), EvalFlags::IsScript);
  eval.pushEmptyFrame();
  bool valid = true;
  expr.visit(makeVisitor(
    [&](auto &, const NamedValueExpression &ref)
    {
      const auto &s = ref.symbol;
      if(const auto *param = s.as_if<ParameterSymbol>())
        valid &= !param->getValue().hasUnknown();
      else if(auto it = reset_levels.find(&s); it != reset_levels.end())
      {
        const auto &path = reset_ports.at(&s);
        ports.insert(path.begin(), path.end());
        if(!eval.findLocal(&s))
          eval.createLocal(&s, SVInt(1, it->second, s.getType().isSigned()));
      }
      else
        valid = false;
    },
    [&](auto &, const HierarchicalValueExpression &) { valid = false; },
    [&](auto &, const CallExpression &) { valid = false; },
    [&](auto &, const IntegerLiteral &l)
    { valid &= !l.getValue().hasUnknown(); },
    [&](auto &, const UnbasedUnsizedIntegerLiteral &l)
    { valid &= !l.getLiteralValue().isUnknown(); }));
  if(!valid || ports.empty())
    return {};
  const auto value = expr.eval(eval);
  if(
    !value.isInteger() || value.hasUnknown() ||
    !eval.getAllDiagnostics().empty())
    return {};
  return value.isTrue();
}

void indexed_designt::index_port(
  const InstanceSymbol &instance,
  const PortSymbol &port,
  irep_idt id)
{
  const auto *input = port.internalSymbol;
  if(reset_levels.contains(input))
    reset_ports[input].insert(id);
  if(top_inputs.count(input))
    steady_inputs.insert(input);
  else if(
    port.direction == ArgumentDirection::In && input && !driven.count(input) &&
    !instance.isTopLevel())
    if(const auto *binding = instance.getPortConnection(port))
      if(const auto *actual = binding->getExpression())
      {
        bool steady = true;
        actual->visit(makeVisitor(
          [&](auto &, const NamedValueExpression &ref)
          {
            steady &= ref.symbol.kind == SymbolKind::Parameter ||
                      steady_inputs.count(&ref.symbol);
          },
          [&](auto &, const HierarchicalValueExpression &) { steady = false; },
          [&](auto &, const CallExpression &) { steady = false; }));
        if(steady)
          steady_inputs.insert(input);
        if(
          steady && port.getType().getBitWidth() == 1 &&
          actual->type->getBitWidth() == 1)
        {
          std::set<irep_idt> ports;
          if(auto level =
               reset_value(*actual, *instance.getParentScope(), ports))
          {
            ports.insert(id);
            reset_ports.emplace(input, std::move(ports));
            reset_levels.emplace(input, *level);
          }
        }
      }
  // Follow only direct scalar input connections. Derived signals and
  // width changes cannot establish a common sampling edge.
  if(
    port.direction == ArgumentDirection::In &&
    port.getType().getBitWidth() == 1)
  {
    if(instance.isTopLevel())
      input_origins.emplace(input, input);
    else if(const auto *binding = instance.getPortConnection(port))
      if(const auto *actual = binding->getExpression())
        if(
          const auto *ref =
            actual->unwrapImplicitConversions().as_if<NamedValueExpression>())
          if(auto origin = input_origins.find(&ref->symbol);
             origin != input_origins.end())
            input_origins.emplace(input, origin->second);
  }
}

bool level_sensitive(const TimingControl &timing)
{
  if(const auto *event = timing.as_if<SignalEventControl>())
    return !event->iffCondition && event->edge == EdgeKind::None;
  if(const auto *list = timing.as_if<EventListControl>())
    return std::all_of(
      list->events.begin(),
      list->events.end(),
      [](const TimingControl *event) { return level_sensitive(*event); });
  return timing.kind == TimingControlKind::ImplicitEvent;
}

// Slang resolves a modport clocking view to the interface block itself.
const ClockingBlockSymbol *clocking_reference(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(!event || event->edge != EdgeKind::None || event->iffCondition)
    return nullptr;
  const auto *ref = event->expr.getSymbolReference();
  return ref ? ref->as_if<ClockingBlockSymbol>() : nullptr;
}

void indexed_designt::index_process(
  const irep_idt &module,
  const ProceduralBlockSymbol &p)
{
  // A gated clock ticks in frames of its master, as its origin tells.
  const auto tick = [&](const Symbol *signal)
  { return gates.clocks.contains(signal) ? signal : canonical(signal); };
  if(p.isFromAssertion)
  {
    // Record every sampling event of the assertion, including those of
    // nested clocks, used named bodies and sampled-function clock
    // arguments. An event that is not a plain posedge records nullptr,
    // so shared_clock fails for the whole design.
    auto events = makeVisitor(
      [&](auto &v, const ClockingAssertionExpr &c)
      {
        const auto *block = clocking_reference(c.clocking);
        assertion_clocks.insert(
          tick(process_edge(block ? block->getEvent() : c.clocking)));
        v.visitDefault(c);
      },
      [&](auto &, const ClockingEventExpression &e)
      { assertion_clocks.insert(tick(process_edge(e.timingControl))); });
    if(auto *a = module_assertion(p))
    {
      const auto &scope = *p.getParentScope();
      if(!a->propertySpec.as_if<ClockingAssertionExpr>())
        if(const auto *block = scope.getCompilation().getDefaultClocking(scope))
          assertion_clocks.insert(
            tick(process_edge(block->as<ClockingBlockSymbol>().getEvent())));
      a->propertySpec.visit(events);
    }
  }
  else if(p.procedureKind == ProceduralBlockKind::Initial)
  {
    // Include all monitor edges in the shared-clock check, even in later
    // modules. A statement repeat binds as a loop, unlike an intra-NBA wait.
    const auto &scope = *p.getParentScope();
    const auto *block = scope.getCompilation().getDefaultClocking(scope);
    const auto record = [&](const TimingControl &event)
    {
      timed_initials.emplace(&p, &event);
      const auto *edge = event.as_if<SignalEventControl>();
      assertion_clocks.insert(
        clocks && edge && clocks->data_use(edge->expr)
          ? nullptr
          : canonical(process_edge(event)));
    };
    bool cycles = false;
    p.getBody().visit(makeVisitor(
      [&](auto &v, const RepeatLoopStatement &loop)
      {
        if(const auto *t = loop.body.as_if<TimedStatement>();
           t && t->timing.kind == TimingControlKind::SignalEvent)
          record(t->timing);
        v.visitDefault(loop);
      },
      [&](auto &, const RepeatedEventControl &t) { record(t.event); },
      [&](auto &, const CycleDelayControl &) { cycles = true; }));
    if(block && (cycles || timed_initials.contains(&p)))
      record(block->as<ClockingBlockSymbol>().getEvent());
  }
  else if(
    (p.procedureKind == ProceduralBlockKind::AlwaysFF ||
     p.procedureKind == ProceduralBlockKind::Always) &&
    !display_process(p))
  {
    const auto *stmt = p.getBody().as_if<TimedStatement>();
    if(stmt && !event_clocks)
    {
      const auto *event = stmt->timing.as_if<SignalEventControl>();
      if(
        (event && event->edge != EdgeKind::None) ||
        (stmt->timing.kind == TimingControlKind::EventList &&
         !level_sensitive(stmt->timing)))
      {
        auto &domain = process_clocks[module];
        const auto reset = async_reset(*stmt);
        const auto *signal = clocks  ? clocks->process_clock(*stmt)
                             : reset ? reset->clock
                                     : process_edge(stmt->timing);
        if(!signal || (domain.signal && !same_clock(domain.signal, signal)))
          domain.mixed = true;
        else
          domain.signal = signal;
        // Recorded before any process is lowered, so a conflicting
        // edge counts in either source order.
        if(reset)
        {
          if(
            domain.reset_clock &&
            !same_clock(domain.reset_clock, tick(reset->clock)))
            domain.reset_only = false;
          domain.reset_clock = tick(reset->clock);
        }
        else if(!signal || (domain.plain && !same_clock(domain.plain, signal)))
          domain.reset_only = false;
        else
          domain.plain = signal;
      }
    }
  }
}
} // namespace slang_to_ebmc
