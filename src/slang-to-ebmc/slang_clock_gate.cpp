#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>

#include <slang/ast/EvalContext.h>
#include <slang/ast/ValuePath.h>

#include "slang_clock.h"
#include "slang_lowering.h"

namespace slang_to_ebmc
{
namespace
{
exprt item(irep_idt id, exprt::operandst operands = {})
{
  return node(id, typet{ID_nil}, std::move(operands));
}

exprt assign(const exprt &lhs, const exprt &rhs)
{
  return item(ID_continuous_assign, {equal_exprt{lhs, rhs}});
}

exprt update(const exprt &lhs, const exprt &rhs)
{
  return item(ID_verilog_non_blocking_assign, {lhs, rhs});
}

exprt root_edge(const std::string &clock, exprt body)
{
  return item(
    ID_event_guard,
    {node(ID_posedge, bool_typet(), {symbol_exprt{clock, bool_typet()}}),
     std::move(body)});
}

symbol_exprt add_local(
  lowering_contextt &ctx,
  const std::string &id,
  const typet &type,
  const source_locationt &location)
{
  symbolt symbol{id, type, ID_Verilog};
  symbol.module = ctx.root;
  symbol.base_name = id.substr(id.rfind('.') + 1);
  symbol.pretty_name = id.substr(id2string(ctx.root).size() + 1);
  symbol.location = location;
  symbol.is_lvalue = true;
  ctx.add(symbol);
  return symbol.symbol_expr();
}

} // namespace

void clock_passt::emit_clock_gate(exprt &items) const
{
  const auto &gate = *clock_gate;
  auto port = [&](const char *name)
  { return ctx.symbols.lookup_ref(gate.ports.at(name)).symbol_expr(); };
  auto where = location(ctx.sources, gate.sync->location);
  auto width = unsignedbv_typet{4};
  auto shift =
    add_local(ctx, name(*gate.sync) + ".__clock_gate_shift", width, where);
  auto enable = add_local(ctx, gate.enable, bool_typet(), where);
  auto clear = from_integer(0, width);
  auto rst_n = port("rstn_i");
  auto effective = if_exprt{rst_n, shift, clear};
  auto advanced = node(
    ID_bitor,
    width,
    {node(ID_shl, width, {effective, from_integer(1, width)}),
     from_integer(1, width)});
  items.operands().push_back(
    assign(port("rstn_o"), extractbit_exprt{effective, 1}));
  items.operands().push_back(assign(enable, extractbit_exprt{effective, 3}));
  items.operands().push_back(
    assign(port("clk_o"), and_exprt{port("clk_i"), enable}));
  items.operands().push_back(item(
    ID_verilog_always,
    {root_edge(gate.clock, update(shift, if_exprt{rst_n, advanced, clear}))}));
}

void clock_passt::emit_clock_gate_branch(
  const clock_gate_brancht &branch,
  exprt &items) const
{
  auto port = [&](std::string_view key)
  {
    return ctx.symbols.lookup_ref(name(*branch.instance->body.find(key)))
      .symbol_expr();
  };
  auto effective = add_local(
    ctx,
    branch.enable,
    bool_typet(),
    location(ctx.sources, branch.instance->location));
  auto local = port("enable");
  auto parent = clock_gate_enable(branch.input);
  items.operands().push_back(assign(
    effective,
    parent.empty()
      ? exprt{local}
      : exprt{and_exprt{symbol_exprt{parent, bool_typet()}, local}}));
  // Each parent output is low during the root low phase. A subsequent
  // root rising edge passes only when every latch sampled an open enable.
  items.operands().push_back(
    assign(port("clk_o"), and_exprt{port("clk_i"), local}));
}

void clock_passt::emit_clock_environment(exprt &items) const
{
  const auto &gate = *clock_gate;
  const auto where = location(ctx.sources, gate.sync->location);
  auto rst_n = symbol_exprt{gate.reset_n, bool_typet()};
  auto prev =
    add_local(ctx, gate.reset_n + "$ENV2_previous", bool_typet(), where);
  auto due = add_local(ctx, gate.reset_n + "$ENV2_due", bool_typet(), where);
  items.operands().push_back(item(
    ID_initial,
    {item(
      ID_block,
      {item(ID_verilog_blocking_assign, {prev, true_exprt{}}),
       item(ID_verilog_blocking_assign, {due, false_exprt{}})})}));
  items.operands().push_back(item(
    ID_verilog_always,
    {root_edge(
      gate.clock,
      item(
        ID_block,
        {update(prev, rst_n),
         update(due, and_exprt{prev, not_exprt{rst_n}})}))}));
}

bool clock_passt::replaces(const InstanceSymbol &instance) const
{
  if(!clock_gate)
    return false;
  if(clock_gate->sync == &instance)
    return true;
  for(const auto &[output, branch] : clock_gate->branches)
    if(branch.instance == &instance)
      return true;
  return false;
}

void clock_passt::emit(const InstanceSymbol &instance, exprt &items) const
{
  if(!clock_gate)
    return;
  if(instance.isTopLevel())
    emit_clock_environment(items);
  else if(&instance == clock_gate->sync)
    emit_clock_gate(items);
  else
    for(const auto &[output, branch] : clock_gate->branches)
      if(branch.instance == &instance)
        emit_clock_gate_branch(branch, items);
}

void gated_writest::record(
  const statement_lowerert &rtl,
  const AssignmentExpression &assignment,
  const exprt &lhs,
  exprt &rhs)
{
  const auto &target = assignment.left();
  auto &ctx = rtl.ctx;
  const auto at = target.sourceRange.start();
  const auto diagnostic =
    "clock gate contract requires a static in-range packed target";
  if(
    target.kind != ExpressionKind::NamedValue &&
    target.kind != ExpressionKind::ElementSelect &&
    target.kind != ExpressionKind::RangeSelect)
    ctx.gap(at, diagnostic);
  if(has_effect(target, false))
    ctx.gap(at, diagnostic);
  EvalContext context(rtl.current.names.scope->asSymbol());
  const ValuePath path(target, context);
  if(
    !path.lsp || !path.isFullyStatic() || !path.rootExpr ||
    path.rootExpr->kind != ExpressionKind::NamedValue)
    ctx.gap(at, diagnostic);
  for(const auto &component : path)
    if(
      !component.type->isIntegral() ||
      (component.kind != ExpressionKind::NamedValue &&
       component.kind != ExpressionKind::ElementSelect &&
       component.kind != ExpressionKind::RangeSelect))
      ctx.gap(at, diagnostic);

  // Slang's static path gives the same inclusive LSB-first interval used
  // by driver analysis, including packed element width and declaration order.
  const auto [lo, hi] = path.lspBounds;
  const auto width = path.rootExpr->type->getBitWidth();
  if(hi < lo || hi >= width || hi - lo + 1 != target.type->getBitWidth())
    ctx.gap(at, diagnostic);
  const auto *symbol = path.rootExpr->getSymbolReference();
  if(!ctx.identifiers.count(symbol) || aggregate(lhs.type()))
    ctx.gap(at, diagnostic);
  targett key{ctx.identifiers.at(symbol), lo, hi};
  auto [it, inserted] = targets.emplace(lhs, key);
  if(!inserted && it->second != key)
    ctx.gap(at, diagnostic);

  // A generate-local reset parameter can differ for each slice.
  if(!has_effect(assignment.right(), false))
  {
    const auto value = assignment.right().eval(context);
    if(value.isInteger())
      rhs = rtl.types.literal(value.integer(), lhs.type(), at);
  }
}

std::optional<exprt> clock_passt::gated_statement(
  statement_lowerert &rtl,
  const ProceduralBlockSymbol &process,
  const TimedStatement &timed) const
{
  if(!clock_gate)
    return {};
  const auto &gate = *clock_gate;
  const auto *list = timed.timing.as_if<EventListControl>();
  const auto *edge = first_event(timed);
  auto enable_id = edge ? gated_clock_enable(edge->expr) : std::string{};
  if(enable_id.empty())
    return {};
  auto at = timed.timing.sourceRange.start();
  if(
    edge->edge != EdgeKind::PosEdge || edge->iffCondition ||
    (process.procedureKind != ProceduralBlockKind::Always &&
     process.procedureKind != ProceduralBlockKind::AlwaysFF))
    ctx.gap(at, "clock gate contract requires a positive-edge clocked process");
  auto enable = symbol_exprt{enable_id, bool_typet()};
  auto with_clock = [&](exprt body)
  {
    auto guard = root_edge(gate.clock, std::move(body));
    auto &sample = guard.operands().front().operands().front();
    const auto where = location(ctx.sources, edge->expr.sourceRange.start());
    sample.add_source_location() = where;
    return guard;
  };
  if(!list)
    return with_clock(item(ID_if, {enable, rtl.statement(timed.stmt, true)}));
  if(list->events.size() != 2)
    ctx.gap(at, "clock gate contract requires one asynchronous reset");
  const auto reset = match_async_reset(timed);
  if(!reset)
    ctx.gap(
      at, "clock gate contract requires a reset edge matching the outer if");
  const auto reset_source =
    clock_gate_reset_source(*reset, enable_id != gate.enable);
  if(!reset_source)
    ctx.gap(
      at,
      "clock gate contract cannot prove the independent asynchronous reset "
      "timing");
  const auto *condition = reset->body;
  auto reset_test =
    boolean(rtl.exprs.expression(*condition->conditions[0].expr));

  gated_writest writes;
  rtl.procedure.gated_writes = &writes;
  const ScopeGuard restore([&] { rtl.procedure.gated_writes = nullptr; });
  auto reset_body = rtl.statement(condition->ifTrue);
  auto normal =
    condition->ifFalse ? rtl.statement(*condition->ifFalse) : item(ID_skip);

  // A constant reset action can be visible before the next root observation
  // even if no gated clock event occurs. Keep private clocked storage for
  // each exactly owned interval and mask only that interval on the original.
  std::map<gated_writest::targett, symbol_exprt> storage;
  auto target = [&](const exprt &lhs)
  {
    const auto found = writes.targets.find(lhs);
    if(found == writes.targets.end())
      ctx.gap(
        at, "clock gate contract requires a static in-range packed target");
    return found->second;
  };
  auto rewrite_reset = [&](auto &&self, exprt &statement) -> void
  {
    if(statement.id() == ID_block)
    {
      for(auto &child : statement.operands())
        self(self, child);
      return;
    }
    if(statement.id() != ID_verilog_non_blocking_assign)
      ctx.gap(
        at,
        "clock gate contract requires constant nonblocking reset assignments");
    auto &assignment = to_verilog_non_blocking_assign(statement);
    auto original = assignment.lhs();
    const auto key = target(original);
    const auto &[id, lo, hi] = key;
    auto value = simplify_expr(assignment.rhs(), namespacet{ctx.symbols});
    if(
      !value.is_constant() || value.type() != original.type() ||
      (value.type().id() != ID_bool && value.type().id() != ID_unsignedbv &&
       value.type().id() != ID_signedbv))
      ctx.gap(at, "clock gate contract requires a known integral reset value");
    assignment.rhs() = std::move(value);
    const auto signal = gate.signals.find(id2string(id));
    if(signal == gate.signals.end() || signal->second->getInitializer())
      ctx.gap(at, "clock gate contract requires an uninitialized reset target");

    const bool partial = original.id() != ID_symbol;
    if(!owns_reset_target(*signal->second, process, lo, hi))
      ctx.gap(
        at, "clock gate contract requires a uniquely driven reset target");

    for(auto it = storage.lower_bound({id, 0, 0}); it != storage.end(); ++it)
    {
      const auto &[other_id, other_lo, other_hi] = it->first;
      if(other_id != id || other_lo > hi)
        break;
      if(lo <= other_hi)
        ctx.gap(at, "clock gate contract has overlapping reset assignments");
    }
    auto raw_name = id2string(id) + "$clock_gate_raw";
    if(partial)
      raw_name += "$" + std::to_string(lo) + "$" + std::to_string(hi);
    auto raw =
      add_local(ctx, raw_name, original.type(), location(ctx.sources, at));
    storage.emplace(key, raw);
    rtl.current.items.operands().push_back(
      assign(original, if_exprt{reset_test, assignment.rhs(), raw})
        .with_source_location(original.source_location()));
    assignment.lhs() = raw;
  };
  rewrite_reset(rewrite_reset, reset_body);
  auto rewrite_normal = [&](auto &&self, exprt &statement) -> void
  {
    if(statement.id() == ID_skip)
      return;
    if(statement.id() == ID_block)
    {
      for(auto &child : statement.operands())
        self(self, child);
      return;
    }
    if(statement.id() == ID_if)
    {
      for(std::size_t i = 1; i < statement.operands().size(); ++i)
        self(self, statement.operands()[i]);
      return;
    }
    if(statement.id() != ID_verilog_non_blocking_assign)
      ctx.gap(at, "clock gate contract requires nonblocking updates");
    auto &assignment = to_verilog_non_blocking_assign(statement);
    auto found = storage.find(target(assignment.lhs()));
    if(
      found == storage.end() || found->second.type() != assignment.lhs().type())
      ctx.gap(
        at,
        "clock gate contract update target lacks a matching constant reset");
    assignment.lhs() = found->second;
  };
  rewrite_normal(rewrite_normal, normal);
  return with_clock(item(
    ID_if,
    {std::move(reset_test),
     std::move(reset_body),
     item(ID_if, {enable, std::move(normal)})}));
}

// The effective enable is sampled on the parent edge. Delays, history,
// implication across ticks and disable conditions cannot be guarded this way.
std::optional<exprt> clock_passt::gated_assertion(
  const ConcurrentAssertionStatement &a,
  const sva_lowerert &sva) const
{
  const auto *timed = a.propertySpec.as_if<ClockingAssertionExpr>();
  const auto *event =
    timed ? timed->clocking.as_if<SignalEventControl>() : nullptr;
  if(!event)
    return {};
  const auto enable = gated_clock_enable(event->expr);
  if(enable.empty())
    return {};
  if(
    a.assertionKind != AssertionKind::Assert ||
    event->edge != EdgeKind::PosEdge || event->iffCondition)
    ctx.gap(
      a.sourceRange.start(),
      "clock gate contract requires an unguarded posedge assert");
  if(ctx.compilation.getDefaultDisable(*sva.current.names.scope))
    ctx.gap(a.sourceRange.start(), "default disable on a gated assertion");
  if(!sva.reporting_action(a.ifFalse))
  {
    // A pure fatal message reports exactly the failure of this assertion.
    const auto *action = a.ifFalse->as_if<ExpressionStatement>();
    const auto *call = action ? action->expr.as_if<CallExpression>() : nullptr;
    if(!call || !call->isSystemCall() || call->getSubroutineName() != "$fatal")
      ctx.gap(a.sourceRange.start(), "assertion action");
    EvalContext evaluation(sva.current.names.scope->asSymbol());
    for(const auto *arg : call->arguments())
      if(has_effect(*arg, false) || !arg->eval(evaluation))
        ctx.gap(a.sourceRange.start(), "effectful gated assertion action");
  }
  auto lower = [&](auto &&self, const AssertionExpr &body) -> exprt
  {
    if(const auto *binary = body.as_if<BinaryAssertionExpr>();
       binary && binary->op == BinaryAssertionOperator::OverlappedImplication)
      return verilog_implies_exprt{
        self(self, binary->left), self(self, binary->right)};
    const auto *simple = body.as_if<SimpleAssertionExpr>();
    if(
      !simple || simple->repetition ||
      simple->expr.kind == ExpressionKind::AssertionInstance ||
      has_effect(simple->expr, false))
      ctx.gap(
        a.sourceRange.start(),
        "clock gate contract requires a single-sample assertion");
    simple->expr.visit(makeVisitor(
      [&](auto &visitor, const CallExpression &call)
      {
        const auto task = call.getSubroutineName();
        if(
          task == "$past" || task == "$rose" || task == "$fell" ||
          task == "$stable" || task == "$changed" || task == "$sampled")
          ctx.gap(
            call.sourceRange.start(),
            "clock gate contract requires a single-sample assertion");
        visitor.visitDefault(call);
      }));
    return boolean(sva.exprs.expression(simple->expr));
  };
  return verilog_implies_exprt{
    symbol_exprt{enable, bool_typet{}}, lower(lower, timed->expr)};
}
} // namespace slang_to_ebmc
