#include <ebmc/ebmc_error.h>
#include <slang/ast/expressions/Operator.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
diagnostic_taskst diagnostic_taskst::parse(const cmdlinet &cmd)
{
  diagnostic_taskst result;
  result.enabled = cmd.isset("ignore-diagnostic-tasks") ||
                   cmd.isset("assert-diagnostic-tasks");
  for(const auto &list : cmd.get_values("assert-diagnostic-tasks"))
  {
    std::string_view rest = list;
    for(;;)
    {
      const auto comma = rest.find(',');
      const auto task = rest.substr(0, comma);
      if(task == "warning" && !result.warning)
        result.warning = true;
      else if(task == "error" && !result.error)
        result.error = true;
      else
        throw ebmc_errort{}.with_exit_code(2)
          << "--assert-diagnostic-tasks expects a comma-separated selection of "
             "warning and error";
      if(comma == std::string_view::npos)
        break;
      rest.remove_prefix(comma + 1);
    }
  }
  return result;
}

verilog_statementt sva_lowerert::diagnostic_assertion(
  SourceLocation at,
  std::string name,
  exprt condition)
{
  at = ctx.sources.getFullyExpandedLoc(at);
  const auto loc = location(ctx.sources, at);
  const auto label =
    name + "_" + id2string(loc.get_line()) + "_" + id2string(loc.get_column());
  auto symbol = new_property(AssertionKind::Assert, label, at);
  // Multiple calls can expand from one macro invocation.
  if(ctx.symbols.has_symbol(symbol.name))
    symbol = new_property(AssertionKind::Assert, {}, at);
  // RTL skips branches with a constant false guard.
  if(ctx.design.check_qualifiers)
    symbol.value = true_exprt{};
  return property_statement(
    std::move(symbol),
    ID_verilog_immediate_assert,
    label,
    std::move(condition));
}

bool display_task(std::string_view name)
{
  return name == "$display" || name == "$write" || name == "$strobe";
}

bool severity_task(std::string_view name)
{
  return name == "$warning" || name == "$error" || name == "$fatal";
}

static void check_diagnostic_argument(
  const lowering_contextt &ctx,
  const Expression &expr,
  bool write)
{
  const auto at = expr.sourceRange.start();
  if(has_effect(expr, write))
    ctx.gap(at, "nested effect in diagnostic argument");
  expr.visit(makeVisitor(
    [&](auto &visitor, const CallExpression &nested)
    {
      const auto name = nested.getSubroutineName();
      if(
        !nested.isSystemCall() ||
        (name != "$signed" && name != "$unsigned" && name != "$bits" &&
         name != "$clog2" && name != "$sformatf" && name != "$time" &&
         name != "$realtime" && name != "$stime"))
        ctx.gap(at, "unsupported call in diagnostic argument");
      visitor.visitDefault(nested);
    },
    [&](auto &, const NewClassExpression &)
    { ctx.gap(at, "class construction in diagnostic argument"); },
    [&](auto &, const NewCovergroupExpression &)
    { ctx.gap(at, "covergroup construction in diagnostic argument"); }));
}

// Reporting actions do not add a second property. They may be discarded
// only if the entire block, including every argument, is inert. On an
// assertion failure the property itself records the failure. Simulation
// termination is never accepted as a pass action or a proof assumption.
bool sva_lowerert::reporting_action(const Statement *stmt, bool fatal) const
{
  if(!stmt || stmt->kind == StatementKind::Empty)
    return true;
  if(const auto *block = stmt->as_if<BlockStatement>())
    return block->blockKind == StatementBlockKind::Sequential &&
           reporting_action(&block->body, fatal);
  if(const auto *list = stmt->as_if<StatementList>())
    return std::all_of(
      list->list.begin(),
      list->list.end(),
      [&](const Statement *item) { return reporting_action(item, fatal); });
  const auto *action = stmt->as_if<ExpressionStatement>();
  const auto *call = action ? action->expr.as_if<CallExpression>() : nullptr;
  if(!call || !call->isSystemCall())
    return false;
  const auto name = call->getSubroutineName();
  if(
    name != "$error" && name != "$warning" && name != "$info" &&
    name != "$display" && name != "$write" &&
    !(fatal &&
      (name == "$fatal" || (name == "$stop" && call->arguments().empty()))))
    return false;
  for(const auto *arg : call->arguments())
    check_diagnostic_argument(ctx, *arg, false);
  return true;
}

verilog_statementt statement_lowerert::diagnostic(const CallExpression &call)
{
  const auto task = call.getSubroutineName();
  const auto &policy = ctx.design.diagnostics;
  if(!policy.enabled && severity_task(task))
  {
    // A constant condition excludes the report.
    if(!ctx.design.omit_reports && !procedure.unevaluated_branch)
      ctx.gap(call.sourceRange.start(), "procedural " + std::string(task));
    for(const auto *arg : call.arguments())
      check_diagnostic_argument(ctx, *arg, false);
    // Ignoring the end of the simulation by $fatal only adds behavior.
    if(!procedure.unevaluated_branch)
      ctx.recovery.omissions.emplace(
        call.sourceRange.start(),
        "procedural " + std::string(task) + " not checked");
    return verilog_statementt{ID_skip};
  }
  const bool selected =
    task == "$error" ? policy.error : task == "$warning" && policy.warning;
  if(!selected && task == "$error")
    ctx.gap(call.sourceRange.start(), "unselected procedural $error");
  if(selected && procedure.assertion_site() == assertion_sitet::restricted)
    ctx.gap(
      call.sourceRange.start(), "diagnostic assertion in a function or loop");

  // Only the explicit diagnostic policy preserves a standalone write.
  // A display task can disappear only if every argument is inert.
  verilog_statementt block{ID_block};
  for(const auto *arg : call.arguments())
  {
    const auto &expr = arg->unwrapImplicitConversions();
    const auto at = expr.sourceRange.start();
    const auto *op = expr.as_if<UnaryExpression>();
    const bool write =
      expr.as_if<AssignmentExpression>() || (op && OpInfo::isLValue(op->op));
    if(display_task(task) && write)
      ctx.gap(at, "side effect in display argument");
    check_diagnostic_argument(ctx, expr, write);
    if(write)
    {
      if(!block.operands().empty())
        ctx.gap(at, "multiple side effects in diagnostic arguments");
      block.operands().push_back(assignment(expr));
    }
  }
  if(selected)
    block.operands().push_back(sva.diagnostic_assertion(
      call.sourceRange.start(), std::string(task), false_exprt{}));
  if(block.operands().empty())
    return verilog_statementt{ID_skip};
  return block;
}
} // namespace slang_to_ebmc
