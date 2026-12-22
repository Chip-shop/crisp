#include <util/arith_tools.h>
#include <util/expr_util.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>

#include <ebmc/ebmc_error.h>
#include <slang/analysis/ClockInference.h>
#include <slang/ast/EvalContext.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/util/ScopeGuard.h>
#include <temporal-logic/sva_sequence_match.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/sequence.h>
#include <verilog/convert_literals.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_lowering.h>

#include "slang_clock.h"
#include "slang_sva.h"

#include <algorithm>

namespace slang_to_ebmc
{
symbolt sva_lowerert::new_property(
  AssertionKind kind,
  std::string label,
  SourceLocation at)
{
  const auto *base =
    // Native has no kind prefix for an unlabeled restrict property.
    kind == AssertionKind::Restrict ? ""
    : kind == AssertionKind::Assume ? "assume"
    : kind == AssertionKind::CoverProperty ||
        kind == AssertionKind::CoverSequence
      ? "cover"
      : "assert";
  if(label.empty())
    label = std::string(base) + "." + std::to_string(++assertions.counter);
  auto symbol = current.named_symbol(ctx, label, bool_typet{}, at);
  symbol.is_property = true;
  return symbol;
}

void recovery_statet::unsupported_property(
  symbolt &symbol,
  AssertionKind kind,
  lowering_gapt gap)
{
  if(strict)
    throw gap;
  set_unsupported_property(symbol.type, gap.construct);
  if(kind == AssertionKind::Assume || kind == AssertionKind::Restrict)
    set_unsupported_assumption(symbol.type);
  property_gaps.push_back(std::move(gap));
}

bool module_contextt::reset_domain(
  const design_indext &design,
  const Symbol *clock) const
{
  const auto it = design.process_clocks.find(names.module);
  if(it == design.process_clocks.end())
    return false;
  const auto &d = it->second;
  return d.reset_clock && d.reset_only &&
         (!d.plain || d.plain == d.reset_clock) &&
         (!clock || clock == d.reset_clock);
}

// The same-tick body after following named properties, their clocks and
// their disables: a state predicate or an overlapped implication between two,
// on the given clock. Each disable condition is collected for the caller.
bool sva_lowerert::same_tick(
  const AssertionExpr &body,
  const Symbol *clock,
  std::vector<const Expression *> &disables) const
{
  const AssertionExpr *e = &body;
  for(;;)
  {
    if(const auto *timed = e->as_if<ClockingAssertionExpr>())
    {
      if(ctx.design.canonical(process_edge(timed->clocking)) != clock)
        return false;
      e = &timed->expr;
      continue;
    }
    if(const auto *guard = e->as_if<DisableIffAssertionExpr>())
    {
      disables.push_back(&guard->condition);
      e = &guard->expr;
      continue;
    }
    const auto *s = e->as_if<SimpleAssertionExpr>();
    const auto *call = s && !s->repetition
                         ? s->expr.as_if<AssertionInstanceExpression>()
                         : nullptr;
    if(!call)
      break;
    if(!call->localVars.empty())
      return false;
    e = &call->body;
  }
  if(state_predicate(*e))
    return true;
  const auto *b = e->as_if<BinaryAssertionExpr>();
  return b && b->op == BinaryAssertionOperator::OverlappedImplication &&
         state_predicate(b->left) && state_predicate(b->right);
}

void sva_lowerert::clocking_item(const ClockingBlockSymbol &block)
{
  const auto *decl =
    block.getSyntax()
      ? block.getSyntax()->as_if<syntax::ClockingDeclarationSyntax>()
      : nullptr;
  if(!decl)
    ctx.timing_gap(block.location, "unsupported clocking block");
  if(!decl->items.empty())
  {
    // Only inputs sampled at the modeled tick can alias their source.
    const auto supported = [&](const ClockingSkew &skew)
    {
      const auto *delay =
        skew.delay ? skew.delay->as_if<DelayControl>() : nullptr;
      if(delay && exprs.integer_constant(delay->expr) == 0)
        throw ebmc_errort{}.with_exit_code(2).with_location(
          location(ctx.sources, delay->sourceRange.start()))
          << "slang frontend: Observed-region #0 clocking input sampling "
             "is not supported in the pre-edge cycle model";
      return skew.edge == EdgeKind::None &&
             (!skew.delay ||
              skew.delay->kind == TimingControlKind::OneStepDelay);
    };
    if(
      !supported(block.getDefaultInputSkew()) ||
      block.getDefaultOutputSkew().hasValue())
      ctx.timing_gap(block.location, "unsupported clocking block");
    for(const auto &member : block.members())
    {
      ctx.check_attributes(member);
      const auto *input = member.as_if<ClockVarSymbol>();
      if(
        !input || input->direction != ArgumentDirection::In ||
        !supported(input->inputSkew) || !input->getInitializer() ||
        has_effect(*input->getInitializer(), false))
        ctx.timing_gap(member.location, "unsupported clocking block");
    }
    if(!ctx.semantics.multi_clock && !shared_clock(clocking_block(block)))
      ctx.timing_gap(block.location, "unverified clocking block clock");
  }
  if(ctx.semantics.multi_clock || (decl->items.empty() && ctx.recovery.strict))
    clocking_block(block);
  auto &item = current.items.module_items().emplace_back(ID_verilog_clocking);
  item.add_source_location() = location(ctx.sources, block.location);
}

const Symbol *sva_lowerert::clocking_block(const ClockingBlockSymbol &block)
{
  const auto *node = block.getSyntax();
  const auto *decl =
    node ? node->as_if<syntax::ClockingDeclarationSyntax>() : nullptr;
  if(
    !decl || decl->globalOrDefault.kind == parsing::TokenKind::GlobalKeyword ||
    !decl->parent ||
    (decl->parent->kind != syntax::SyntaxKind::ModuleDeclaration &&
     decl->parent->kind != syntax::SyntaxKind::InterfaceDeclaration))
    ctx.timing_gap(block.location, "unsupported clocking block");
  if(ctx.semantics.multi_clock)
  {
    exprs.sampling_edge(block.getEvent());
    return nullptr;
  }
  const auto &event = current.posedge(ctx, block.getEvent());
  if(ctx.design.clocks && ctx.design.clocks->data_use(event.expr))
    ctx.timing_gap(block.location, "gated clocking block");
  return ctx.design.canonical(process_edge(block.getEvent()));
}

const Symbol *sva_lowerert::assertion_clock(const TimingControl &timing)
{
  if(const auto *block = clocking_reference(timing))
    return clocking_block(*block);
  const auto &event = current.posedge(ctx, timing);
  if(ctx.design.clocks && ctx.design.clocks->data_use(event.expr))
    ctx.timing_gap(timing.sourceRange.start(), "nested gated assertion clock");
  return ctx.design.canonical(process_edge(timing));
}

const ConcurrentAssertionStatement *
module_assertion(const ProceduralBlockSymbol &p)
{
  if(!p.isFromAssertion)
    return nullptr;
  const auto &body = p.getBody();
  const auto *block = body.as_if<BlockStatement>();
  return (block ? block->body : body).as_if<ConcurrentAssertionStatement>();
}

bool sva_lowerert::shared_clock(const Symbol *clock) const
{
  if(!ctx.design.input_origins.contains(clock))
    return false;
  const auto matches = [&](const Symbol *signal)
  { return ctx.design.same_clock(clock, signal); };
  for(const auto &[module, domain] : ctx.design.process_clocks)
    if(domain.mixed || !matches(domain.signal))
      return false;
  return std::all_of(
    ctx.design.assertion_clocks.begin(),
    ctx.design.assertion_clocks.end(),
    matches);
}

// A conjunct !first excludes frame zero only if first is initialized high
// and its sole writer clears it unconditionally on the sampling edge.
bool sva_lowerert::excludes_first_frame(const Expression &test) const
{
  if(const auto *both = test.as_if<BinaryExpression>();
     both && both->op == BinaryOperator::LogicalAnd)
    return excludes_first_frame(both->left()) ||
           excludes_first_frame(both->right());
  const auto *neg = test.as_if<UnaryExpression>();
  if(!neg || neg->op != UnaryOperator::LogicalNot)
    return false;
  const auto *ref = neg->operand().as_if<NamedValueExpression>();
  if(
    !ref || ref->symbol.kind != SymbolKind::Variable ||
    !ref->type->isScalar() || !ref->symbol.getInitializer() ||
    has_effect(*ref->symbol.getInitializer(), false) ||
    exprs.integer_constant(*ref->symbol.getInitializer(), true) != 1)
    return false;

  const ProceduralBlockSymbol *writer = nullptr;
  for(const auto *driver : history_drivers->getDrivers(ref->symbol))
  {
    if(driver->flags.has(analysis::DriverFlags::Initializer))
      continue;
    if(writer)
      return false;
    writer = driver->containingSymbol->as_if<ProceduralBlockSymbol>();
    if(!writer)
      return false;
  }
  if(
    !writer || (writer->procedureKind != ProceduralBlockKind::Always &&
                writer->procedureKind != ProceduralBlockKind::AlwaysFF))
    return false;
  const auto *timed = writer->getBody().as_if<TimedStatement>();
  if(!timed || process_edge(timed->timing) != current.process_clock)
    return false;
  // Driver analysis coalesces writes in a process. Reject another use
  // of the flag there, including a conditional reset that re-arms it.
  unsigned uses = 0;
  timed->stmt.visit(makeVisitor([&](auto &, const ValueExpressionBase &value)
                                { uses += &value.symbol == &ref->symbol; }));
  if(uses != 1)
    return false;
  const auto clears = [&](const Statement &s)
  {
    const auto *stmt = s.as_if<ExpressionStatement>();
    const auto *a = stmt ? stmt->expr.as_if<AssignmentExpression>() : nullptr;
    return a && a->isNonBlocking() && !a->timingControl &&
           a->left().kind == ExpressionKind::NamedValue &&
           a->left().getSymbolReference() == &ref->symbol &&
           !has_effect(a->right(), false) &&
           exprs.integer_constant(a->right(), true) == 0;
  };
  const auto *block = timed->stmt.as_if<BlockStatement>();
  const auto &body = block ? block->body : timed->stmt;
  if(const auto *list = body.as_if<StatementList>())
    return std::any_of(
      list->list.begin(),
      list->list.end(),
      [&](const Statement *s) { return clears(*s); });
  return clears(body);
}

// Restrict sampling to processes containing just guards and checks. A
// prior blocking assignment would change the preponed value being sampled.
void sva_lowerert::guard_history(const Statement &body)
{
  if(!history_drivers || !ctx.design.top_inputs.contains(current.process_clock))
    return;
  std::vector<const Expression *> guards;
  const auto checks = [&](auto &&self, const Statement &s) -> bool
  {
    if(const auto *block = s.as_if<BlockStatement>())
      return self(self, block->body);
    if(const auto *list = s.as_if<StatementList>())
      return std::all_of(
        list->list.begin(),
        list->list.end(),
        [&](const Statement *stmt) { return self(self, *stmt); });
    if(const auto *cond = s.as_if<ConditionalStatement>())
    {
      if(cond->conditions.size() != 1 || cond->conditions.front().pattern)
        return false;
      guards.push_back(cond->conditions.front().expr);
      return self(self, cond->ifTrue) &&
             (!cond->ifFalse || self(self, *cond->ifFalse));
    }
    return s.kind == StatementKind::ImmediateAssertion ||
           s.kind == StatementKind::Empty;
  };
  if(
    !checks(checks, body) || guards.empty() ||
    !shared_clock(current.process_clock))
    return;
  for(const auto *guard : guards)
    if(has_effect(*guard, false))
      return;

  auto &samples = assertions.samples;
  for(const auto *guard : guards)
    if(excludes_first_frame(*guard))
      guard->visit(makeVisitor(
        [&](auto &, const CallExpression &call)
        {
          if(
            call.isSystemCall() && call.getSubroutineName() == "$past" &&
            call.arguments().size() == 1)
            samples.frames.emplace(&call, 1);
        }));
  samples.shared = !samples.frames.empty();
}

std::optional<exprt> sva_lowerert::default_disable(const Expression &pending)
{
  // In slot mode bind the default at each use, with its sampling event.
  if(ctx.semantics.multi_clock)
    return {};
  try
  {
    const auto local = ctx.recovery.property_scope();
    const syntax::SyntaxNode *node = pending.unwrapImplicitConversions().syntax;
    while(node && node->kind != syntax::SyntaxKind::DefaultDisableDeclaration)
      node = node->parent;
    if(
      !node || !node->parent ||
      node->parent->kind == syntax::SyntaxKind::GenerateRegion ||
      !node->as<syntax::DefaultDisableDeclarationSyntax>().attributes.empty())
      ctx.gap(
        pending.sourceRange.start(), "unsupported default disable declaration");
    return disable_condition(pending);
  }
  catch(const lowering_gapt &error)
  {
    if(ctx.recovery.strict)
      throw;
    assertions.invalid_defaults.emplace(&pending, error);
    return {};
  }
}

exprt sva_lowerert::disable_condition(const Expression &e, bool bound_input)
  const
{
  // The RTL builder evaluates disable and the property in the same state.
  // A register written in the NBA region can change before disable is tested.
  e.visit(makeVisitor(
    [&](auto &, const NamedValueExpression &ref)
    {
      if(ref.symbol.kind == SymbolKind::Parameter)
        return;
      auto it = ctx.identifiers.find(&ref.symbol);
      if(
        (!current.names.top && !bound_input) ||
        (bound_input && !ctx.design.input_origins.count(&ref.symbol)) ||
        it == ctx.identifiers.end() ||
        !ctx.symbols.lookup_ref(it->second).is_input ||
        ctx.symbols.lookup_ref(it->second).is_output)
        ctx.gap(ref.sourceRange.start(), "state-dependent disable iff");
    },
    [&](auto &, const HierarchicalValueExpression &ref)
    { ctx.gap(ref.sourceRange.start(), "hierarchical disable iff"); },
    [&](auto &visitor, const CallExpression &expr)
    {
      if(!expr.isSystemCall())
        ctx.gap(expr.sourceRange.start(), "call in disable iff");
      // A module-level $sampled operand explicitly requests this frame,
      // even inside an otherwise unsampled disable condition.
      if(
        expr.getSubroutineName() != "$sampled" || current.process_clock ||
        !assertions.samples.active)
        visitor.visitDefault(expr);
    }));
  // Sampling a direct reset input cannot observe an NBA update.
  if(const auto *call = e.as_if<CallExpression>();
     call && call->isSystemCall() && call->getSubroutineName() == "$sampled" &&
     call->arguments().size() == 1)
  {
    const auto *ref = call->arguments()[0]->as_if<NamedValueExpression>();
    if(ref && ctx.design.top_inputs.contains(&ref->symbol))
      return boolean(exprs.expression(*ref), ctx.semantics.four_state);
  }
  return boolean(exprs.expression(e), ctx.semantics.four_state);
}

// Slang keeps evaluated bounds, but ##n and ##[n:n] have different native
// records. Recover the written constant's type and spelling independently.
constant_exprt sva_lowerert::delay_bound(
  const syntax::ExpressionSyntax &syntax,
  uint32_t ticks) const
{
  using K = syntax::SyntaxKind;
  const auto at = syntax.sourceRange().start();
  if(const auto *parens = syntax.as_if<syntax::ParenthesizedExpressionSyntax>())
    return delay_bound(*parens->expression, ticks);
  exprt value;
  if(parameterized_assertion(syntax))
    value = from_integer(ticks, integer_typet{});
  else if(syntax.kind == K::IntegerLiteralExpression)
  {
    const std::string text{syntax.getFirstToken().rawText()};
    value = convert_integral_literal(text);
    set_literal_spelling(value, text);
  }
  else if(syntax.kind == K::IdentifierName)
  {
    const auto *param =
      current.names.scope->find(syntax.getFirstToken().valueText());
    auto it = ctx.identifiers.find(param);
    if(
      !param || param->kind != SymbolKind::Parameter ||
      it == ctx.identifiers.end())
      ctx.gap(at, "delay parameter");
    value = ctx.symbols.lookup_ref(it->second).value;
  }
  else if(
    syntax.kind == K::AddExpression || syntax.kind == K::SubtractExpression ||
    syntax.kind == K::MultiplyExpression)
  {
    // Use the elaborated result for arithmetic on signed integer constants.
    // Propagate the left operand's integer annotation as native folding does.
    const auto &bin = syntax.as<syntax::BinaryExpressionSyntax>();
    auto operand_type = [&](const syntax::ExpressionSyntax &operand) -> typet
    {
      if(operand.kind == K::IntegerLiteralExpression)
        return convert_integral_literal(
                 std::string(operand.getFirstToken().rawText()))
          .type();
      if(operand.kind == K::IdentifierName)
      {
        auto it = ctx.identifiers.find(
          current.names.scope->find(operand.getFirstToken().valueText()));
        if(
          it != ctx.identifiers.end() &&
          ctx.symbols.lookup_ref(it->second).is_macro)
          return ctx.symbols.lookup_ref(it->second).type;
      }
      ctx.gap(at, "delay arithmetic operand");
    };
    const auto type = operand_type(*bin.left);
    if(
      type.id() != ID_signedbv || to_signedbv_type(type).get_width() != 32 ||
      operand_type(*bin.right) != type)
      ctx.gap(at, "delay arithmetic type");
    value = from_integer(ticks, type);
  }
  else
    ctx.gap(at, "delay expression");
  if(!value.is_constant() || numeric_cast<mp_integer>(value) != ticks)
    ctx.gap(at, "delay constant conversion");
  value.add_source_location() = location(ctx.sources, at);
  return to_constant_expr(value);
}

// Slang normalizes [*n] and [*n:n] to the same range. Keep the original
// selector so the typed module still distinguishes the two spellings.
exprt sva_lowerert::repeat_sequence(
  const SequenceRepetition &rep,
  const syntax::SyntaxNode *node,
  exprt operand,
  SourceLocation at) const
{
  const syntax::SequenceRepetitionSyntax *written = nullptr;
  for(; node && !written; node = node->parent)
  {
    if(const auto *s = node->as_if<syntax::SimpleSequenceExprSyntax>())
      written = s->repetition;
    else if(
      const auto *p = node->as_if<syntax::ParenthesizedSequenceExprSyntax>())
      written = p->repetition;
  }
  const auto &range = rep.range;
  if(
    !range.max && !range.min && written && written->selector &&
    rep.kind == SequenceRepetition::Consecutive &&
    operand.id() == ID_sva_boolean && assertions.samples.monitor)
  {
    const auto *bounds = written->selector->as_if<syntax::RangeSelectSyntax>();
    if(
      bounds &&
      bounds->left->kind == syntax::SyntaxKind::IntegerLiteralExpression &&
      bounds->right->getFirstToken().kind == parsing::TokenKind::Dollar)
      return sva_sequence_repetition_star_exprt{
        std::move(operand),
        from_integer(0, integer_typet{}),
        infinity_exprt{integer_typet{}}};
  }
  if(!range.max || !written || !written->selector || *range.max < range.min)
    ctx.gap(at, "unbounded or invalid repetition");

  auto count = [&](const syntax::ExpressionSyntax &expr, uint32_t n)
  {
    // Use the elaborated count for constant arithmetic. check_sequence
    // still charges each copy and rejects oversized expansions.
    if(
      expr.kind != syntax::SyntaxKind::IntegerLiteralExpression &&
      !parameterized_assertion(expr))
    {
      if(expr.kind == syntax::SyntaxKind::IntegerVectorExpression)
        ctx.gap(at, "nonliteral repetition count");
      return from_integer(n, integer_typet{});
    }
    return delay_bound(expr, n);
  };
  if(rep.kind != SequenceRepetition::Consecutive)
  {
    if(
      !written->selector->as_if<syntax::BitSelectSyntax>() || !range.min ||
      range.min != *range.max || operand.type().id() != ID_bool)
      ctx.gap(at, "nonconsecutive repetition count or operand");
    auto n = from_integer(range.min, integer_typet{});
    if(rep.kind == SequenceRepetition::GoTo)
      return sva_sequence_goto_repetition_exprt{
        std::move(operand), std::move(n)};
    return sva_sequence_non_consecutive_repetition_exprt{
      std::move(operand), std::move(n)};
  }
  if(const auto *single = written->selector->as_if<syntax::BitSelectSyntax>())
    return sva_sequence_repetition_star_exprt{
      std::move(operand), count(*single->expr, range.min)};
  const auto *bounds = written->selector->as_if<syntax::RangeSelectSyntax>();
  if(!bounds || *range.max == 0)
    ctx.gap(at, "invalid or all-empty repetition range");
  return sva_sequence_repetition_star_exprt{
    std::move(operand),
    count(*bounds->left, range.min),
    count(*bounds->right, *range.max)};
}

// The shared rewriter cannot safely handle empty matches in these
// contexts. Bound both copied operands and the number of ways the
// sequence matcher can combine alternatives before handing it the tree.
std::size_t sva_lowerert::check_sequence(
  const exprt &property,
  SourceLocation at,
  bool trigger) const
{
  constexpr std::size_t limit = 4096;
  const auto excessive = [&]()
  { ctx.gap(at, "repetition expansion exceeds 4096 terms"); };
  const auto product = [&](std::size_t a, std::size_t b)
  {
    if(b && a > limit / b)
      excessive();
    return a * b;
  };
  struct sizet
  {
    std::size_t terms = 0;
    std::size_t matches = 1;
    bool has_empty = false;
    std::size_t span = 0;
    unsigned stars = 0;
  };
  const auto visit = [&](auto &&self, const exprt &e) -> sizet
  {
    if(e.id() == ID_sva_sequence_property_instance)
      return self(
        self, to_sva_sequence_property_instance_expr(e).declaration().cond());
    if(e.id() == ID_sva_case)
    {
      // Case items live in an untyped list, outside the ordinary operand walk.
      sizet total{0, 0, false, 0};
      for(const auto &item : to_sva_case_expr(e).case_items())
      {
        const auto arm = self(self, item.result());
        if(arm.stars)
          excessive();
        total.terms += std::max<std::size_t>(1, arm.terms);
        total.matches += arm.matches;
        total.has_empty |= arm.has_empty;
        total.span = std::max(total.span, arm.span);
        if(total.terms > limit || total.matches > limit)
          excessive();
      }
      return total;
    }
    if(e.id() == ID_sva_boolean)
      return {1, 1, false, 1};
    if(
      e.id() == ID_sva_sequence_goto_repetition ||
      e.id() == ID_sva_sequence_non_consecutive_repetition)
    {
      const auto count = numeric_cast_v<std::size_t>(
        to_sva_sequence_repetition_expr(e).repetitions());
      if(count > limit)
        excessive();
      // Iteration may inspect every remaining tick. Do not multiply
      // these histories by another set of possible match points.
      return {count, limit, false, limit};
    }
    if(e.id() == ID_sva_sequence_repetition_star)
    {
      const auto &rep = to_sva_sequence_repetition_star_expr(e);
      if(rep.is_unbounded())
        // A Boolean star is bounded at matching time by the remaining frames.
        return {1, 1, true, limit, 1};
      const auto lo = numeric_cast_v<std::size_t>(
        rep.is_range() ? rep.from() : rep.repetitions());
      const auto hi =
        rep.is_range() ? numeric_cast_v<std::size_t>(rep.to()) : lo;
      if(hi > limit)
        excessive();
      const auto child = self(self, rep.op());
      if(trigger && child.matches > 1)
        ctx.gap(at, "repeated sequence with multiple matches");
      if(child.stars)
        excessive();
      if(child.has_empty)
        ctx.gap(at, "repeated sequence with empty match");
      // Sum n copies and m^n match paths for each allowed length n.
      sizet result{0, 0, lo == 0, std::min(limit + 1, hi * child.span)};
      std::size_t paths = 1;
      for(std::size_t n = 0; n <= hi; ++n)
      {
        if(n)
          paths = product(paths, child.matches);
        if(n >= lo)
        {
          result.terms += n ? product(n, child.terms) : 1;
          result.matches += paths;
          if(result.terms > limit || result.matches > limit)
            excessive();
        }
      }
      return result;
    }
    sizet result;
    const bool choice = e.id() == ID_sva_or;
    if(choice)
      result.matches = 0;
    for(const auto &op : e.operands())
      if(
        op.type().id() == ID_verilog_sva_sequence ||
        op.type().id() == ID_verilog_sva_property)
      {
        const auto child = self(self, op);
        result.stars += child.stars;
        result.has_empty |= child.has_empty;
        result.terms += child.terms;
        result.span = e.id() == ID_sva_cycle_delay
                        ? result.span + child.span
                        : std::max(result.span, child.span);
        result.matches = choice ? result.matches + child.matches
                                : product(result.matches, child.matches);
        if(result.terms > limit || result.matches > limit)
          excessive();
      }
    if(e.id() == ID_sva_cycle_delay)
    {
      const auto &delay = to_sva_cycle_delay_expr(e);
      const auto lo = numeric_cast_v<std::size_t>(delay.from());
      auto hi = lo;
      if(delay.is_range())
      {
        if(result.has_empty)
          ctx.gap(at, "empty sequence in ranged delay");
        hi = numeric_cast_v<std::size_t>(delay.to());
        result.matches = product(result.matches, hi - lo + 1);
      }
      result.span += hi;
      if(delay.lhs().is_not_nil() && result.span)
        --result.span;
      result.span = std::min(result.span, limit + 1);
    }
    if(e.id() == ID_sva_sequence_within)
    {
      // Each endpoint of the containing sequence permits a fresh start
      // of the inner sequence at every tick through that endpoint.
      result.matches =
        product(result.matches, std::max<std::size_t>(1, result.span));
    }
    // Allow at most quadratic endpoint enumeration. Keep stars out of
    // constructs that multiply alternatives or duplicate the sequence.
    if(result.stars > 2 || (result.stars && result.matches != 1))
      excessive();
    if(e.id() == ID_sva_sequence_first_match && result.has_empty)
      ctx.gap(at, "empty sequence in first_match");
    return result;
  };
  const auto size = visit(visit, property);
  if(
    trigger && (size.stars || size.has_empty || size.span > limit ||
                size.matches * size.span > 65536))
    ctx.gap(at, "empty, unbounded or excessive sequence expansion");
  return size.span;
}

std::size_t sva_lowerert::expand_sequence(
  exprt &sequence,
  SourceLocation at,
  bool locals) const
{
  const auto expand = [&](auto &&self, exprt &e) -> void
  {
    if(e.id() == ID_sva_sequence_property_instance)
    {
      auto body =
        to_sva_sequence_property_instance_expr(e).declaration().cond();
      e = std::move(body);
      return self(self, e);
    }
    if(
      !locals &&
      (e.id() == ID_sva_sequence_match_items || e.id() == ID_sva_local))
      ctx.gap(at, "sequence expansion with match actions or locals");
    for(auto &op : e.operands())
      self(self, op);
  };
  expand(expand, sequence);
  return check_sequence(sequence, at, true);
}

// A reset can cancel an unfinished match, but cannot rescue a path that
// already failed. Keep each candidate's tests at their decision frames,
// including the extra tick before the consequent of #=#.
exprt sva_lowerert::disabled_property(
  exprt reset,
  exprt body,
  SourceLocation at) const
{
  const auto &property =
    body.id() == ID_sva_sequence_property_instance
      ? to_sva_sequence_property_instance_expr(body).declaration().cond()
      : body;
  if(
    (property.id() != ID_sva_overlapped_followed_by &&
     property.id() != ID_sva_nonoverlapped_followed_by) ||
    to_sva_followed_by_expr(property).antecedent().id() == ID_sva_boolean)
    return sva_disable_iff_exprt{std::move(reset), std::move(body)};

  const auto &follow = to_sva_followed_by_expr(property);
  auto sequence = follow.antecedent();
  expand_sequence(sequence, at);
  exprt paths = nil_exprt{};
  try
  {
    for(const auto &match : LTL_sequence_matches(sequence))
    {
      exprt path = follow.consequent();
      auto op = property.id();
      for(auto it = match.cond_vector.rbegin(); it != match.cond_vector.rend();
          ++it)
      {
        path = sva_followed_by_exprt{
          sva_boolean_exprt{*it, verilog_sva_sequence_typet{}},
          op,
          std::move(path)};
        op = ID_sva_nonoverlapped_followed_by;
      }
      path = sva_disable_iff_exprt{reset, std::move(path)};
      if(paths.is_nil())
        paths = std::move(path);
      else
        paths = sva_or_exprt{
          std::move(paths), std::move(path), verilog_sva_property_typet{}};
    }
  }
  catch(const sva_sequence_match_unsupportedt &)
  {
    ctx.gap(at, "unsupported disabled followed-by sequence");
  }
  if(paths.is_nil())
    ctx.gap(at, "empty disabled followed-by sequence");
  return paths;
}

// A sequence triggers at the end of any nonempty match (16.9.11).
// Anchor each alternative at this tick, testing its earlier conditions
// against history. A match cannot have started before frame zero.
exprt sva_lowerert::triggered(const CallExpression &call, AssertionKind kind)
  const
{
  const auto at = call.sourceRange.start();
  const auto args = call.arguments();
  const auto *seq = args.size() == 1
                      ? args.front()->as_if<AssertionInstanceExpression>()
                      : nullptr;
  if(!seq || !seq->type->isSequenceType() || !assertions.samples.shared)
    ctx.timing_gap(at, "sequence trigger without a shared clock");
  auto sequence = named_call(*seq, kind, true);
  const auto span = expand_sequence(sequence, at, true);

  // Let the word-level matcher handle per-attempt local initialization,
  // ordered captures and branching. Keep each local-free expression opaque
  // until its sample frame is known, before any Verilog RTL conversion.
  const auto sample = [&](auto &&self, exprt &value) -> void
  {
    if(value.is_nil() || value.is_constant() || value.id() == ID_sva_local)
      return;
    if(has_subexpr(value, ID_sva_local))
    {
      for(auto &op : value.operands())
        self(self, op);
      return;
    }
    symbol_exprt slot{"$sample", value.type()};
    slot.set(ID_value, value);
    value = std::move(slot);
  };
  sequence.visit_post(
    [&](exprt &e)
    {
      // The matcher addresses fixed local slices by bit offset.
      if(
        e.id() != ID_sva_local && is_sva_local_target(e) &&
        is_signed_or_unsigned_bitvector(e.operands().front().type()))
      {
        auto select = e.id() == ID_verilog_bit_select
                        ? verilog_lower_bit_select_lvalue(e)
                        : verilog_lowering_node(e);
        select = simplify_expr(std::move(select), namespacet{ctx.symbols});
        if(
          (select.id() == ID_extractbit || select.id() == ID_extractbits) &&
          select.operands()[1].is_constant())
          e = std::move(select);
      }
      else if(e.id() == ID_sva_boolean)
        sample(sample, to_sva_boolean_expr(e).op());
      else if(e.id() == ID_verilog_blocking_assign)
      {
        auto &assignment = to_binary_expr(e);
        if(
          assignment.lhs().id() != ID_sva_local &&
          assignment.lhs().id() != ID_extractbit &&
          assignment.lhs().id() != ID_extractbits)
          ctx.gap(at, "nonconstant local capture in triggered sequence");
        sample(sample, assignment.rhs());
      }
    });
  const auto past = [&](exprt value, size_t ticks) -> exprt
  {
    if(!ticks)
      return value;
    verilog_function_callt history;
    history.function() = verilog_identifier_exprt{"$past"};
    history.function().remove(ID_type);
    history.type() = value.type();
    history.arguments() = {
      std::move(value), from_integer(ticks, integer_typet{})};
    history.add_source_location() = location(ctx.sources, at);
    return history;
  };
  std::map<irep_idt, std::size_t> frames;
  for(std::size_t i = 0; i < span; ++i)
    frames.emplace(timeframe_identifier(i, "$sample"), i);
  exprt::operandst alternatives;
  for(const auto &match : instantiate_sequence(std::move(sequence), 0, span))
  {
    if(match.empty_match() || match.is_pending())
      continue;
    const auto end = numeric_cast_v<std::size_t>(match.end_time());
    auto condition = match.condition();
    condition.visit_post(
      [&](exprt &e)
      {
        if(e.id() != ID_symbol)
          return;
        const auto frame = frames.find(e.get(ID_identifier));
        if(frame == frames.end() || frame->second > end)
          ctx.gap(at, "unsupported triggered sequence sample");
        e = past(
          static_cast<const exprt &>(e.find(ID_value)), end - frame->second);
      });
    alternatives.push_back(
      and_exprt{past(true_exprt{}, end), std::move(condition)});
  }
  return disjunction(alternatives);
}

static bool inferred_clock(const ClockingAssertionExpr &timed)
{
  const auto *event = timed.clocking.as_if<SignalEventControl>();
  return event && event->edge == EdgeKind::None && !event->iffCondition &&
         analysis::ClockInference::isInferredClockCall(event->expr);
}

exprt sva_lowerert::assertion_expr(
  const AssertionExpr &a,
  AssertionKind kind,
  bool sequence) const
{
  const auto at = a.syntax ? a.syntax->sourceRange().start() : SourceLocation{};
  // A named property may put its inferred event after disable iff.
  if(const auto *timed = a.as_if<ClockingAssertionExpr>();
     timed && assertions.samples.active && inferred_clock(*timed))
    return assertion_expr(timed->expr, kind, sequence);
  const auto finish = [&](exprt value) -> exprt
  {
    if(sequence)
      return value;
    return sva_sequence_property_exprt{std::move(value)};
  };
  if(!sequence)
    if(auto value = temporal_property(a, kind, at))
      return std::move(*value);
  if(const auto *simple = a.as_if<SimpleAssertionExpr>())
  {
    if(simple->expr.bad())
      ctx.gap(at, "invalid bound assertion expression");
    if(const auto *call = simple->expr.as_if<AssertionInstanceExpression>())
    {
      if(simple->repetition)
        ctx.gap(at, "repeated named sequence");
      return named_call(*call, kind, sequence);
    }
    auto value =
      boolean(exprs.expression(simple->expr), ctx.semantics.four_state);
    if(!simple->repetition)
    {
      if(!sequence)
        return value;
      return sva_boolean_exprt{std::move(value), verilog_sva_sequence_typet{}};
    }
    if(simple->repetition->kind == SequenceRepetition::Consecutive)
      value = sva_boolean_exprt{std::move(value), verilog_sva_sequence_typet{}};
    return finish(repeat_sequence(
      *simple->repetition,
      simple->expr.unwrapImplicitConversions().syntax,
      std::move(value),
      at));
  }
  if(const auto *group = a.as_if<SequenceWithMatchExpr>())
  {
    if(!group->matchItems.empty() && !group->repetition)
      return finish(match_items(
        assertion_expr(group->expr, kind, true), group->matchItems, at));
    if(
      !group->matchItems.empty() || !group->repetition ||
      group->repetition->kind != SequenceRepetition::Consecutive ||
      !group->expr.syntax)
      ctx.gap(at, "sequence match items or repetition");
    return finish(repeat_sequence(
      *group->repetition,
      group->expr.syntax->parent,
      assertion_expr(group->expr, kind, true),
      at));
  }
  if(const auto *first = a.as_if<FirstMatchAssertionExpr>())
  {
    auto matched = node(
      ID_sva_sequence_first_match,
      verilog_sva_sequence_typet{},
      {assertion_expr(first->seq, kind, true), nil_exprt{}});
    return finish(match_items(std::move(matched), first->matchItems, at));
  }
  if(const auto *sw = a.as_if<StrongWeakAssertionExpr>(); sw && !sequence)
  {
    auto s = assertion_expr(sw->expr, kind, true);
    if(sw->strength == StrongWeakAssertionExpr::Strong)
      return sva_strong_exprt{ID_sva_strong, std::move(s)};
    return sva_weak_exprt{ID_sva_weak, std::move(s)};
  }

  if(const auto *concat = a.as_if<SequenceConcatExpr>())
  {
    exprt lhs = nil_exprt{};
    for(const auto &element : concat->elements)
    {
      auto rhs = assertion_expr(*element.sequence, kind, true);
      const auto start = element.delayRange.start();
      if(!start)
      {
        if(lhs.is_not_nil())
          ctx.gap(at, "missing sequence delay");
        lhs = std::move(rhs);
        continue;
      }

      const auto &range = element.delay;
      auto it = ctx.design.delays.find(start);
      if(!range.max || *range.max < range.min || it == ctx.design.delays.end())
        ctx.gap(start, "unbounded or invalid sequence delay");
      const auto &written = *it->second;
      if(written.delayVal)
        lhs = sva_cycle_delay_exprt{
          std::move(lhs),
          delay_bound(*written.delayVal, range.min),
          std::move(rhs)};
      else if(
        const auto *bounds = written.range->as_if<syntax::RangeSelectSyntax>())
        lhs = sva_cycle_delay_exprt{
          std::move(lhs),
          delay_bound(*bounds->left, range.min),
          delay_bound(*bounds->right, *range.max),
          std::move(rhs)};
      else
        ctx.gap(start, "cycle delay selector");
      lhs.add_source_location() = location(ctx.sources, start);
    }
    if(lhs.id() != ID_sva_cycle_delay)
      ctx.gap(at, "missing delayed sequence");
    return finish(std::move(lhs));
  }

  if(const auto *binary = a.as_if<BinaryAssertionExpr>())
  {
    using B = BinaryAssertionOperator;
    if(
      binary->op == B::And || binary->op == B::Or ||
      binary->op == B::Intersect || binary->op == B::Within ||
      binary->op == B::Throughout)
    {
      // Property-level and/or are not sequence composition. Require a
      // sequence on each side, except for the Boolean guard of throughout.
      const bool throughout = binary->op == B::Throughout;
      auto lhs = assertion_expr(binary->left, kind, !throughout);
      if(throughout && lhs.type().id() != ID_bool)
        ctx.gap(at, "non-Boolean throughout guard");
      auto rhs = assertion_expr(binary->right, kind, true);
      const auto id = binary->op == B::And         ? ID_sva_and
                      : binary->op == B::Or        ? ID_sva_or
                      : binary->op == B::Intersect ? ID_sva_sequence_intersect
                      : binary->op == B::Within    ? ID_sva_sequence_within
                                                   : ID_sva_sequence_throughout;
      return finish(node(
        id, verilog_sva_sequence_typet{}, {std::move(lhs), std::move(rhs)}));
    }
    if(sequence)
      ctx.gap(at, "sequence operand required");
    const bool followed_by = binary->op == B::OverlappedFollowedBy ||
                             binary->op == B::NonOverlappedFollowedBy;
    if(
      followed_by || binary->op == B::OverlappedImplication ||
      binary->op == B::NonOverlappedImplication)
    {
      auto lhs = assertion_expr(binary->left, kind, true);
      auto rhs = assertion_expr(binary->right, kind, false);
      if(followed_by)
        return sva_followed_by_exprt{
          std::move(lhs),
          binary->op == B::OverlappedFollowedBy
            ? ID_sva_overlapped_followed_by
            : ID_sva_nonoverlapped_followed_by,
          std::move(rhs)};
      if(binary->op == B::OverlappedImplication)
        return sva_overlapped_implication_exprt{std::move(lhs), std::move(rhs)};
      return sva_non_overlapped_implication_exprt{
        std::move(lhs), std::move(rhs)};
    }
  }
  ctx.gap(at, "property " + std::string(toString(kind)));
}

// Keep each atom's local event through hierarchy binding. Only the leading
// event launches an attempt and is qualified by a procedural site guard.
exprt sva_lowerert::clocked_predicate(
  const ConcurrentAssertionStatement &a,
  bool module_level)
{
  const auto at = a.sourceRange.start();
  if(
    a.assertionKind != AssertionKind::Assert &&
    a.assertionKind != AssertionKind::Assume &&
    a.assertionKind != AssertionKind::CoverProperty &&
    a.assertionKind != AssertionKind::CoverSequence)
    ctx.gap(at, "unsupported assertion kind in --slang-multi-clock");
  if(!module_level && !current.process_event)
    ctx.timing_gap(
      at, "concurrent assertion outside an edge-triggered process");

  const auto predicate =
    [&](const Expression &e, const exprt &edge, bool control)
  {
    if(has_effect(e, false, &ctx.design, true))
      ctx.gap(e.sourceRange.start(), "effectful assertion operand");
    auto &samples = assertions.samples;
    samples.edge = &edge;
    samples.control = control;
    const ScopeGuard restore(
      [&]
      {
        samples.edge = nullptr;
        samples.control = false;
      });
    return boolean(exprs.expression(e), ctx.semantics.four_state);
  };

  exprt first = nil_exprt{}, last = nil_exprt{};
  const Expression *disable = nullptr;
  bool implication = false, abort = false;
  exprt scope_edge = nil_exprt{}, explicit_edge = nil_exprt{};
  const auto lower = [&](
                       auto &&self,
                       const AssertionExpr &item,
                       exprt edge,
                       unsigned delay,
                       bool range) -> exprt
  {
    const auto loc = item.syntax ? item.syntax->sourceRange().start() : at;
    if(const auto *clock = item.as_if<ClockingAssertionExpr>())
    {
      if(!inferred_clock(*clock))
      {
        edge = exprs.sampling_edge(clock->clocking);
        if(explicit_edge.is_not_nil() && explicit_edge != edge)
          ctx.timing_gap(loc, "conflicting assertion clocks");
        explicit_edge = edge;
      }
      return self(self, clock->expr, edge, delay, range);
    }
    if(const auto *d = item.as_if<DisableIffAssertionExpr>())
    {
      if(disable || first.is_not_nil() || abort)
        ctx.gap(loc, "nested disable iff in --slang-multi-clock");
      disable = &d->condition;
      return self(self, d->expr, edge, delay, range);
    }
    const auto atom = [&]
    {
      if(edge.is_nil())
        ctx.gap(loc, "missing sampling event");
      if(first.is_nil())
      {
        if(!module_level && edge != *current.process_event)
          ctx.timing_gap(loc, "conflicting assertion clocks");
        first = edge;
      }
      else if(edge != last && (delay > 1 || range))
        ctx.gap(loc, "cross-clock delay requires ##0 or ##1");
      last = edge;
      explicit_edge.make_nil();
      if(abort && scope_edge.is_nil())
        scope_edge = edge;
    };
    if(const auto *s = item.as_if<SimpleAssertionExpr>(); s && !s->repetition)
    {
      if(const auto *call = s->expr.as_if<AssertionInstanceExpression>())
      {
        if(!call->localVars.empty())
          ctx.gap(loc, "assertion locals in --slang-multi-clock");
        return self(self, call->body, edge, delay, range);
      }
      atom();
      return node(
        ID_verilog_clocked,
        bool_typet{},
        {edge, predicate(s->expr, edge, false)});
    }
    if(const auto *seq = item.as_if<SequenceConcatExpr>())
    {
      exprt lhs = nil_exprt{};
      for(const auto &part : seq->elements)
      {
        const auto start = part.delayRange.start();
        if(!start)
        {
          lhs = self(self, *part.sequence, edge, delay, range);
          continue;
        }
        const auto ticks = part.delay.min;
        if(part.delay.max != ticks)
          ctx.gap(start, "variable or unbounded sequence delay");
        if(ticks > 4096)
          ctx.gap(start, "sequence delay exceeds 4096 wait stages");
        if(lhs.is_nil())
        {
          // A leading ##k has an implicit true source at the local event.
          atom();
          lhs = node(ID_verilog_clocked, bool_typet{}, {edge, true_exprt{}});
        }
        auto written = ctx.design.delays.find(start);
        const bool ranged =
          written != ctx.design.delays.end() && written->second->range;
        auto rhs = self(self, *part.sequence, edge, ticks, ranged);
        lhs = sva_cycle_delay_exprt{
          std::move(lhs), from_integer(ticks, integer_typet{}), std::move(rhs)};
      }
      if(lhs.is_not_nil())
        return lhs;
    }
    using B = BinaryAssertionOperator;
    if(const auto *b = item.as_if<BinaryAssertionExpr>();
       b && !implication &&
       (b->op == B::OverlappedImplication ||
        b->op == B::NonOverlappedImplication))
    {
      implication = true;
      auto lhs = self(self, b->left, edge, delay, range);
      auto rhs =
        self(self, b->right, edge, b->op == B::NonOverlappedImplication, false);
      if(b->op == B::OverlappedImplication)
        return sva_overlapped_implication_exprt{std::move(lhs), std::move(rhs)};
      return sva_non_overlapped_implication_exprt{
        std::move(lhs), std::move(rhs)};
    }
    if(const auto *op = item.as_if<AbortAssertionExpr>(); op && !abort)
    {
      abort = true;
      auto operand = self(self, op->expr, edge, delay, range);
      if(op->isSync && edge != scope_edge)
        ctx.timing_gap(loc, "ambiguous synchronous abort clock");
      auto condition = predicate(op->condition, scope_edge, true);
      if(op->isSync)
        condition =
          node(ID_verilog_clocked, bool_typet{}, {scope_edge, condition});
      return sva_abort_exprt{
        abort_id(*op), std::move(condition), std::move(operand)};
    }
    ctx.gap(
      loc,
      "temporal concurrent or deferred assertion outside the deterministic "
      "fragment");
  };

  exprt edge = module_level ? nil_exprt{} : *current.process_event;
  if(module_level)
    if(
      const auto *block =
        ctx.compilation.getDefaultClocking(*current.names.scope))
      edge = exprs.sampling_edge(block->as<ClockingBlockSymbol>().getEvent());
  auto body = lower(lower, a.propertySpec, edge, 0, false);
  if(!disable)
    disable = ctx.compilation.getDefaultDisable(*current.names.scope);
  auto result = node(ID_verilog_clocked, bool_typet{}, {first, body});
  if(disable)
    result.add_to_operands(predicate(*disable, first, true));
  result.add_source_location() = location(ctx.sources, at);
  if(a.propertySpec.syntax)
  {
    auto source = a.propertySpec.syntax->toString();
    std::replace(source.begin(), source.end(), '\n', ' ');
    set_property_source(result, source);
  }
  return result;
}

exprt sva_lowerert::property_condition(
  const ConcurrentAssertionStatement &a,
  bool module_level,
  bool unlabeled)
{
  const auto at = a.sourceRange.start();
  if(ctx.semantics.multi_clock)
    return clocked_predicate(a, module_level);
  const auto *timing = a.propertySpec.as_if<ClockingAssertionExpr>();
  const auto &spec = timing ? timing->expr : a.propertySpec;
  const auto *disable = spec.as_if<DisableIffAssertionExpr>();
  const auto *fallback =
    ctx.compilation.getDefaultDisable(*current.names.scope);
  const bool inherited = fallback && !disable && !declared_disable(spec);
  if(
    !ctx.semantics.four_state &&
    a.assertionKind == AssertionKind::CoverProperty && unlabeled &&
    current.names.top && !current.names.in_checker() && !disable && !inherited)
    ctx.gap(at, "unlabeled cover property");
  if(inherited)
  {
    auto rejected = assertions.invalid_defaults.find(fallback);
    if(rejected != assertions.invalid_defaults.end())
      throw rejected->second;
  }
  const auto &body = disable ? disable->expr : spec;
  if(ctx.semantics.four_state)
  {
    // Each operand is observed independently. Only a definite true
    // antecedent starts an implication attempt.
    const auto atom = [](const AssertionExpr &a)
    {
      const auto *simple = a.as_if<SimpleAssertionExpr>();
      return simple && !simple->repetition &&
             !simple->expr.as_if<AssertionInstanceExpression>();
    };
    const auto *b = body.as_if<BinaryAssertionExpr>();
    const bool implication =
      b &&
      (b->op == BinaryAssertionOperator::OverlappedImplication ||
       b->op == BinaryAssertionOperator::NonOverlappedImplication) &&
      atom(b->left) && atom(b->right);
    const auto *u = body.as_if<UnaryAssertionExpr>();
    const bool negation =
      u && u->op == UnaryAssertionOperator::Not && atom(u->expr);
    if(!(atom(body) || implication || negation))
      ctx.gap(at, "temporal assertion with --four-state");
  }
  const auto kind = a.assertionKind;
  const auto *event =
    timing ? timing->clocking.as_if<SignalEventControl>() : nullptr;
  const bool named_clock = event && event->edge == EdgeKind::None;
  // A contract certifies all process edges before lowering. A property on
  // its root uses the ordinary SVA checks including history and cost bounds.
  const bool contract_root = ctx.design.clocks &&
                             ctx.design.clocks->has_contract() &&
                             current.names.top && module_level && timing &&
                             !named_clock && !disable && !fallback;
  bool sampled = false;
  const Symbol *clock = current.process_clock;
  if(timing)
  {
    if(!module_level)
      ctx.timing_gap(at, "procedural clocking event");
    if(!current.process_clock || !inferred_clock(*timing))
      clock = assertion_clock(timing->clocking);
    if(
      current.process_clock &&
      !ctx.design.same_clock(clock, current.process_clock))
      ctx.timing_gap(at, "conflicting procedural checker clock");
  }
  else if(!clock)
  {
    if(
      const auto *block =
        ctx.compilation.getDefaultClocking(*current.names.scope))
      clock = clocking_block(block->as<ClockingBlockSymbol>());
  }
  const bool checker_clock =
    current.names.in_checker() && clock && shared_clock(clock);
  const bool flat =
    contract_root || (module_level && clock &&
                      (current.names.scope == flat_scope || checker_clock) &&
                      !disable && !fallback);
  const bool sequence_cover = kind == AssertionKind::CoverSequence;
  const bool cover = sequence_cover || kind == AssertionKind::CoverProperty;
  const bool disabled_cover = cover && (disable || inherited);
  const bool shared_cover =
    cover && module_level && clock &&
    (disabled_cover || !current.names.top || current.names.in_checker()) &&
    shared_clock(clock);
  if(cover && !flat && !shared_cover)
    ctx.gap(at, "property " + std::string(toString(kind)));

  if(
    fallback && !disable &&
    (current.names.scope->asSymbol().kind == SymbolKind::GenerateBlock ||
     current.names.generate_region))
  {
    auto parent = current.names.scope->asSymbol().getParentScope();
    if(
      current.names.generate_region ||
      (parent && ctx.compilation.getDefaultDisable(*parent) == fallback))
      ctx.gap(at, "inherited generate disable iff");
  }
  // The clock proof follows direct input bindings through the entire
  // hierarchy. Check the reset's own input origin in disable_condition.
  const bool bound_input = !flat_scope && module_level && disable && timing &&
                           !fallback && shared_clock(clock);
  if(
    !flat_scope && !ctx.design.process_clocks.empty() &&
    (disable || fallback) && !bound_input)
    ctx.timing_gap(at, "disable iff across instance clocks");

  const auto *simple = body.as_if<SimpleAssertionExpr>();
  // A top-level monitor may observe the same binary RTL signals as a flat
  // assertion when all events share its clock. Keep the operator checks:
  // e.g., a case comparison could still distinguish an explicit X.
  const auto widened = [&]
  {
    if(
      flat_scope || !clock || !module_level || (disable && !bound_input) ||
      fallback ||
      (kind != AssertionKind::Assert && kind != AssertionKind::Assume) ||
      !shared_clock(clock))
      return false;
    // The four-state path above already restricted the property to
    // typed predicates and simple implications on this shared clock.
    if(ctx.semantics.four_state)
      return true;
    bool ok = true;
    const auto folded_int = [&](const Expression &e) -> std::optional<int64_t>
    {
      EvalContext context(current.names.scope->asSymbol());
      const auto value = e.eval(context);
      if(!value.isInteger() || value.integer().hasUnknown())
        return {};
      const auto result = value.integer().as<int64_t>();
      if(!result || (!value.integer().isSigned() && *result < 0))
        return {};
      return result;
    };
    const auto event = [&](const TimingControl &t)
    {
      const auto *s = ctx.design.canonical(process_edge(t));
      ok &= s && ctx.design.assertion_clocks.count(s) != 0;
    };
    const bool child_monitor = bound_input && !current.names.top;
    const bool monitor = (current.names.top || child_monitor) &&
                         !ctx.design.process_clocks.empty();
    const auto signal = [&](const ValueSymbol &s)
    {
      return monitor &&
             (s.kind == SymbolKind::Variable || s.kind == SymbolKind::Net) &&
             (s.getParentScope()->asSymbol().kind == SymbolKind::InstanceBody ||
              (bound_input && s.getParentScope()->asSymbol().kind ==
                                SymbolKind::GenerateBlock)) &&
             ctx.identifiers.contains(&s);
    };
    bool checking_wire = false;
    auto check = makeVisitor(
      [&](auto &v, const ClockingAssertionExpr &c)
      {
        event(c.clocking);
        c.expr.visit(v);
      },
      [&](auto &, const ClockingEventExpression &e) { event(e.timingControl); },
      // named_call checks the disable condition against the input ports.
      [&](auto &v, const DisableIffAssertionExpr &d)
      {
        ok &= current.names.top;
        d.expr.visit(v);
      },
      // Backstop: every unlisted expression node keeps E104's type veto.
      [&]<typename T>(auto &v, const T &e)
        requires std::is_base_of_v<Expression, T>
      {
        ok &= !e.type->isFourState();
        v.visitDefault(e);
      },
      // A checked clock hierarchy may also read a directly initialized
      // top wire. Apply the same two-state proof to its sole driver, with
      // no recursion through further initialized nets.
      [&](auto &v, const NamedValueExpression &e)
      {
        if(
          !e.type->isFourState() || ctx.design.top_inputs.count(&e.symbol) ||
          (monitor && e.symbol.kind == SymbolKind::EnumValue &&
           folded_int(e)) ||
          (bound_input && e.symbol.kind == SymbolKind::Parameter &&
           folded_int(e)) ||
          (signal(e.symbol) &&
           (bound_input ||
            ctx.symbols.lookup_ref(ctx.identifiers.at(&e.symbol)).is_output)))
          return;
        if(
          (ctx.design.clocks || (monitor && bound_input)) && !checking_wire &&
          current.names.top && e.symbol.getParentScope() == current.names.scope)
          if(
            const auto *init =
              ctx.design.clocks ? ctx.design.clocks->wire_initializer(e.symbol)
              : history_drivers
                ? clock_passt::wire_initializer(e.symbol, *history_drivers)
                : nullptr)
          {
            checking_wire = true;
            init->visit(v);
            checking_wire = false;
            return;
          }
        ok = false;
      },
      [&](auto &, const HierarchicalValueExpression &e)
      {
        ok &=
          (interface_member(e.symbol) && !e.type->isFourState()) ||
          (signal(e.symbol) && !e.ref.isUpward() && !e.ref.isViaIfacePort());
      },
      [&](auto &v, const MemberAccessExpression &e)
      {
        ok &= monitor && e.member.kind == SymbolKind::Field;
        e.value().visit(v);
      },
      [&](auto &, const ArbitrarySymbolExpression &) { ok = false; },
      [&](auto &, const IntegerLiteral &l)
      { ok &= !l.getValue().hasUnknown(); },
      [&](auto &, const UnbasedUnsizedIntegerLiteral &l)
      { ok &= !l.getLiteralValue().isUnknown(); },
      [&](auto &v, const UnaryExpression &u)
      {
        using U = UnaryOperator;
        switch(u.op)
        {
        case U::Plus:
        case U::Minus:
        case U::BitwiseNot:
        case U::BitwiseAnd:
        case U::BitwiseOr:
        case U::BitwiseXor:
        case U::BitwiseNand:
        case U::BitwiseNor:
        case U::BitwiseXnor:
        case U::LogicalNot:
          break;
        default:
          ok = false;
          break;
        }
        u.operand().visit(v);
      },
      [&](auto &v, const BinaryExpression &b)
      {
        using B = BinaryOperator;
        switch(b.op)
        {
        case B::Add:
        case B::Subtract:
        case B::Multiply:
        case B::BinaryAnd:
        case B::BinaryOr:
        case B::BinaryXor:
        case B::BinaryXnor:
        case B::LogicalAnd:
        case B::LogicalOr:
        case B::LogicalImplication:
        case B::LogicalEquivalence:
        case B::Equality:
        case B::Inequality:
        case B::LessThan:
        case B::LessThanEqual:
        case B::GreaterThan:
        case B::GreaterThanEqual:
        case B::LogicalShiftLeft:
        case B::LogicalShiftRight:
        case B::ArithmeticShiftLeft:
        case B::ArithmeticShiftRight:
          break;
        default:
          // Divide, Mod, Power, case/wildcard equalities stay rejected.
          ok = false;
          break;
        }
        b.left().visit(v);
        b.right().visit(v);
      },
      [&](auto &v, const ConversionExpression &c)
      {
        // Integral conversions (including logic'(x)) follow their operand.
        ok &= c.type->isIntegral();
        c.operand().visit(v);
      },
      [&](auto &v, const ConcatenationExpression &c)
      {
        for(const auto *op : c.operands())
          op->visit(v);
      },
      [&](auto &v, const ReplicationExpression &r)
      {
        const auto count = folded_int(r.count());
        ok &= count && *count > 0;
        r.count().visit(v);
        r.concat().visit(v);
      },
      [&](auto &v, const ConditionalExpression &c)
      {
        ok &= c.conditions.size() == 1 && !c.conditions.front().pattern;
        v.visitDefault(c);
      },
      [&](auto &v, const ElementSelectExpression &s)
      {
        if(s.type->isFourState())
        {
          const auto idx = folded_int(s.selector());
          const bool vec =
            s.value().type->isPackedArray() ||
            s.value().type->isPredefinedInteger() ||
            (monitor && s.value().type->getCanonicalType().kind ==
                          SymbolKind::FixedSizeUnpackedArrayType);
          if(!vec)
            ok = false;
          else
          {
            const auto range = s.value().type->getFixedRange();
            const auto &index = *s.selector().type;
            // A dynamic select is safe when every possible binary index
            // lies in the declared range, so no out-of-bounds X is read.
            if(idx)
              ok &= *idx >= range.lower() && *idx <= range.upper();
            else
              ok &= bound_input && !index.isSigned() &&
                    index.getBitWidth() < 32 && range.lower() <= 0 &&
                    (int64_t{1} << index.getBitWidth()) - 1 <= range.upper();
          }
        }
        s.value().visit(v);
        s.selector().visit(v);
      },
      [&](auto &v, const RangeSelectExpression &s)
      {
        if(s.type->isFourState())
        {
          const auto left = folded_int(s.left());
          const auto right = folded_int(s.right());
          const bool vec = s.value().type->isPackedArray() ||
                           s.value().type->isPredefinedInteger();
          if(!vec || !left || !right)
            ok = false;
          else
          {
            const auto range = s.value().type->getFixedRange();
            const auto in_bounds = [&](int64_t pt)
            { return pt >= range.lower() && pt <= range.upper(); };
            if(s.getSelectionKind() == RangeSelectionKind::Simple)
              ok &= in_bounds(*left) && in_bounds(*right);
            else
            {
              const bool up =
                s.getSelectionKind() == RangeSelectionKind::IndexedUp;
              ok &= *right > 0 && in_bounds(*left) &&
                    *right - 1 <=
                      (up ? range.upper() - *left : *left - range.lower());
            }
          }
        }
        s.value().visit(v);
        s.left().visit(v);
        s.right().visit(v);
      },
      [&](auto &v, const AssignmentExpression &a)
      {
        ok &= !a.isCompound() && !a.isNonBlocking();
        a.left().visit(v);
        a.right().visit(v);
      },
      [&](auto &v, const CallExpression &c)
      {
        const auto function = c.isSystemCall()
                                ? system_function(c.getSubroutineName())
                                : system_functiont::unknown;
        if(!c.isSystemCall() && monitor && ctx.design.pure_call(c))
        {
          v.visitDefault(c);
          return;
        }
        if(!c.isSystemCall() || function == system_functiont::countbits)
        {
          ok = false;
          return;
        }
        if(function == system_functiont::sampled)
        {
          for(const auto *arg : c.arguments())
          {
            if(
              arg->kind != ExpressionKind::EmptyArgument &&
              arg->kind != ExpressionKind::ClockingEvent)
              arg->visit(v);
          }
          return;
        }
        if(function == system_functiont::bit_vector)
        {
          // Keep the hierarchy guard against observing projected X/Z bits.
          // Size queries on four-state types must still fold to a constant.
          const auto name = c.getSubroutineName();
          if(array_query(name))
            ok &= folded_int(c).has_value();
          else if(c.arguments().size() != 1)
            ok = false;
          else if(child_monitor && (name == "$onehot" || name == "$onehot0"))
            c.arguments()[0]->visit(v);
          else if(c.arguments()[0]->type->isFourState())
            ok &= name == "$clog2" && folded_int(c).has_value();
          else
            c.arguments()[0]->visit(v);
          return;
        }
        ok &= !c.type->isFourState() && folded_int(c).has_value();
      },
      [&](auto &v, const AssertionInstanceExpression &call)
      {
        for(const auto *var : call.localVars)
          ok &= !var->getType().isFourState();
        v.visitDefault(call);
      });
    body.visit(check);
    return ok;
  };
  // Only the established flat Boolean cover twin uses this special path.
  bool dual = false;
  if(const auto *neg = body.as_if<UnaryAssertionExpr>();
     neg && neg->op == UnaryAssertionOperator::Not && !neg->range)
  {
    if(auto *strong = neg->expr.as_if<StrongWeakAssertionExpr>();
       strong && strong->strength == StrongWeakAssertionExpr::Strong)
    {
      const auto *operand = strong->expr.as_if<SimpleAssertionExpr>();
      if(!flat || kind != AssertionKind::Assert || !operand)
        ctx.gap(at, "property " + std::string(toString(kind)));
      if(!operand->repetition)
      {
        simple = operand;
        dual = true;
      }
    }
  }
  if(!simple || simple->repetition)
  {
    if(
      kind == AssertionKind::CoverProperty &&
      !((contract_root || shared_cover) && body.as_if<SequenceConcatExpr>()))
      ctx.gap(at, "property " + std::string(toString(kind)));
    if(
      (!clock ||
       (!flat_scope && !contract_root && !checker_clock && !shared_cover)) &&
      !widened())
    {
      const auto *u = body.as_if<UnaryAssertionExpr>();
      if(
        !module_level || !current.names.top || disable || fallback ||
        (kind != AssertionKind::Assert && kind != AssertionKind::Assume) ||
        !u || u->op != UnaryAssertionOperator::Always || u->range)
        ctx.gap(at, "property " + std::string(toString(kind)));
      // The generated wrapper can also carry a same-tick implication.
      if(!state_predicate(u->expr))
      {
        auto *b = u->expr.as_if<BinaryAssertionExpr>();
        if(
          !clock || !b ||
          b->op != BinaryAssertionOperator::OverlappedImplication ||
          !state_predicate(b->left) || !state_predicate(b->right))
          ctx.gap(at, "non-Boolean invariant");
      }
      if(
        clock ? !shared_clock(clock)
              : (!flat_scope || !ctx.design.process_clocks.empty()))
        ctx.timing_gap(at, "unverified invariant clock");
    }
  }
  // Count the elaborated call tree before copying any declaration bodies.
  std::size_t instances = 0;
  std::vector<const CallExpression *> triggers;
  bool in_trigger = false;
  auto check_calls = makeVisitor(
    [&](auto &visitor, const CaseAssertionExpr &cases)
    {
      cases.expr.visit(visitor);
      for(const auto &arm : ordered_case(cases, at))
      {
        for(const auto *label : arm.expressions)
          label->visit(visitor);
        arm.body->visit(visitor);
      }
    },
    [&](auto &visitor, const AssertionInstanceExpression &call)
    {
      if(!module_level)
        ctx.gap(at, "procedural named assertion");
      if(++instances > 4096)
        ctx.gap(at, "named assertion expansion exceeds 4096 calls");
      // Native numbers all named property and sequence uses, including
      // those without locals. Keep declaration symbols out of the RTL.
      const auto number = ++assertions.instance;
      for(const auto *var : call.localVars)
      {
        exprt local{
          ID_sva_local, types.type(var->getType(), var->location, var)};
        local.set(ID_base_name, std::string(var->name));
        local.set(
          ID_identifier,
          current.names.prefix + std::string(call.symbol.name) + "." +
            std::string(var->name) + "::" + std::to_string(number));
        local.add_source_location() = location(ctx.sources, var->location);
        if(!assertions.samples.locals.emplace(var, std::move(local)).second)
          ctx.gap(at, "shared assertion local");
      }
      if(
        !in_trigger &&
        (dual || (kind == AssertionKind::CoverProperty && !shared_cover)))
        ctx.gap(at, "named cover or dual");
      const auto *timed = call.body.as_if<ClockingAssertionExpr>();
      if(timed)
      {
        // Slang leaves a defaulted event formal as an inferred-clock call.
        // In a single clock domain it inherits the verified enclosing event.
        const auto *signal =
          inferred_clock(*timed) ? clock : assertion_clock(timed->clocking);
        if(!signal)
          ctx.timing_gap(at, "unresolved inferred clock");
        if(clock && !ctx.design.same_clock(clock, signal))
          ctx.timing_gap(at, "conflicting named assertion clock");
        clock = signal;
      }
      if(
        !flat_scope && !shared_cover &&
        !call.body.as_if<SimpleAssertionExpr>() && !widened())
      {
        const auto *guard =
          (timed ? timed->expr : call.body).as_if<DisableIffAssertionExpr>();
        if(
          !current.names.top || !simple || &simple->expr != &call || !guard ||
          !call.localVars.empty() || !state_predicate(guard->expr) ||
          !shared_clock(clock))
          ctx.timing_gap(at, "unverified named assertion clock");
      }
      visitor.visitDefault(call);
    },
    [&](auto &, const ClockingEventExpression &event)
    {
      const auto *signal = assertion_clock(event.timingControl);
      if(clock && !ctx.design.same_clock(clock, signal))
        ctx.timing_gap(
          event.sourceRange.start(), "conflicting sampled-value clock");
      clock = signal;
    },
    [&](auto &visitor, const CallExpression &call)
    {
      if(call.isSystemCall())
      {
        const auto function = system_function(call.getSubroutineName());
        if(
          function == system_functiont::bit_vector ||
          function == system_functiont::enum_method)
          return visitor.visitDefault(call);
        if(call.getSubroutineName() == "$inferred_clock")
          return;
        if(call.getSubroutineName() == "$inferred_disable")
        {
          const auto rejected = assertions.invalid_defaults.find(fallback);
          if(rejected != assertions.invalid_defaults.end())
            throw rejected->second;
          return;
        }
        if(call.getSubroutineName() == "$sampled")
          return visitor.visitDefault(call);
        if(call.getSubroutineName() == "triggered")
        {
          if(in_trigger)
            ctx.gap(at, "nested sequence trigger");
          in_trigger = true;
          visitor.visitDefault(call);
          in_trigger = false;
          triggers.push_back(&call);
          sampled = true;
          return;
        }
        if(dual || (cover && !ctx.semantics.four_state))
          ctx.gap(at, "sampled cover or dual");
        sampled = true;
      }
      visitor.visitDefault(call);
    });
  const ScopeGuard clear_locals([&] { assertions.samples.locals.clear(); });
  body.visit(check_calls);
  if(const auto hazard = temporal_hazard(body, disable || inherited, cover))
    ctx.gap(at, hazard.reason);
  if(auto domain = ctx.design.process_clocks.find(current.names.module);
     domain != ctx.design.process_clocks.end())
  {
    // A flat design whose only extra edges are recognized asynchronous
    // resets: a same-tick check on the clock sees the per-transition model
    // native builds for the same processes.
    std::vector<const Expression *> disables;
    if(disable)
      disables.push_back(&disable->condition);
    bool reset_exempt = module_level && !fallback && flat_scope &&
                        current.names.scope == flat_scope && clock &&
                        current.reset_domain(ctx.design, clock) && !sampled &&
                        same_tick(body, clock, disables);
    // Every disable condition, at the site or in a named body, reads
    // module inputs only and calls nothing.
    for(const auto *condition : disables)
      condition->visit(makeVisitor(
        [&](auto &, const NamedValueExpression &n)
        { reset_exempt &= direct_input(n.symbol); },
        [&](auto &, const HierarchicalValueExpression &)
        { reset_exempt = false; },
        [&](auto &, const ArbitrarySymbolExpression &)
        { reset_exempt = false; },
        [&](auto &, const CallExpression &) { reset_exempt = false; }));
    if(
      !reset_exempt &&
      (domain->second.mixed ||
       (clock && !ctx.design.same_clock(domain->second.signal, clock))))
      ctx.timing_gap(at, "conflicting sampling event");
  }
  assertions.samples.active = clock;
  const bool no_mixed = std::none_of(
    ctx.design.process_clocks.begin(),
    ctx.design.process_clocks.end(),
    [](const auto &entry) { return entry.second.mixed; });
  assertions.samples.shared = assertions.samples.active &&
                              (flat_scope || (shared_clock(clock) && no_mixed));
  assertions.samples.monitor =
    !flat_scope && current.names.top && module_level &&
    !ctx.design.process_clocks.empty() && assertions.samples.shared;
  assertions.samples.frames = history_frames(body);
  const ScopeGuard restore(
    [&]
    {
      assertions.samples.active = nullptr;
      assertions.samples.shared = false;
      assertions.samples.monitor = false;
      assertions.samples.frames.clear();
      assertions.samples.triggered.clear();
    });
  for(const auto *call : triggers)
    assertions.samples.triggered.emplace(call, triggered(*call, kind));
  auto result =
    dual ? boolean(exprs.expression(simple->expr), ctx.semantics.four_state)
         : assertion_expr(body, kind, sequence_cover || disabled_cover);
  if(disabled_cover)
  {
    // A cover requires a complete, enabled match. Sequence disable is
    // normalized to !reset throughout each candidate, including its end.
    result = sva_sequence_disable_iff_exprt{
      disable_condition(disable ? disable->condition : *fallback, bound_input),
      std::move(result)};
    if(!sequence_cover)
      result = sva_sequence_property_exprt{std::move(result)};
  }
  else if(disable || inherited)
    result = disabled_property(
      disable_condition(disable ? disable->condition : *fallback, bound_input),
      std::move(result),
      at);
  if(dual)
    result = sva_not_exprt{sva_strong_exprt{
      ID_sva_strong,
      sva_boolean_exprt{std::move(result), verilog_sva_sequence_typet{}}}};
  check_sequence(result, at);
  // A simple predicate also samples once per transition. Check the
  // entire hierarchy, including processes in later sibling instances.
  if(clock && !flat_scope && !shared_clock(clock))
    ctx.timing_gap(at, "conflicting sampling event");
  if(clock && !current.process_clock)
    current.clock = clock;
  if(ctx.semantics.four_state && sampled && a.propertySpec.syntax)
  {
    auto source = a.propertySpec.syntax->toString();
    std::replace(source.begin(), source.end(), '\n', ' ');
    set_property_source(result, source);
  }
  return result;
}

verilog_statementt sva_lowerert::assertion(
  const Statement &s,
  const std::string &label,
  assertion_sitet site)
{
  const bool checker = site == assertion_sitet::procedural_checker;
  const bool module_level = site == assertion_sitet::module || checker;
  const auto *immediate = s.as_if<ImmediateAssertionStatement>();
  const auto *concurrent = s.as_if<ConcurrentAssertionStatement>();
  const auto at = s.sourceRange.start();
  if(!immediate && !concurrent)
    ctx.gap(at, "assertion statement");
  const auto kind =
    immediate ? immediate->assertionKind : concurrent->assertionKind;
  const auto *pass = immediate ? immediate->ifTrue : concurrent->ifTrue;
  const auto *fail = immediate ? immediate->ifFalse : concurrent->ifFalse;
  // Reject actions before any property-local recovery. They may write RTL
  // or contain another assertion, even when the outer check is unsupported.
  auto gated = concurrent && module_level && ctx.design.clocks
                 ? ctx.design.clocks->gated_assertion(*concurrent, *this)
                 : std::nullopt;
  if(
    !reporting_action(pass) ||
    (!gated &&
     !reporting_action(
       fail, ctx.semantics.four_state && kind == AssertionKind::Assert)))
    ctx.gap(at, "assertion action");
  if(site == assertion_sitet::restricted || kind == AssertionKind::Expect)
    ctx.gap(at, "assertion in an unsupported procedural context");
  if(ctx.semantics.four_state && immediate && immediate->isDeferred)
    ctx.gap(at, "deferred assertion with --four-state");
  if(
    !ctx.semantics.multi_clock && immediate && immediate->isDeferred &&
    !immediate->isFinal)
    ctx.gap(at, "deferred #0 assertion");
  if(immediate)
    immediate->cond.visit(makeVisitor(
      // The expression visitor sees arguments, not the called body.
      // Skipping a check must never discard a hidden write.
      [&](auto &visitor, const CallExpression &call)
      {
        if(!ctx.design.pure_call(call))
          ctx.gap(at, "call in immediate assertion");
        visitor.visitDefault(call);
      },
      [&](auto &, const AssignmentExpression &)
      { ctx.gap(at, "assignment in immediate assertion"); },
      [&](auto &visitor, const UnaryExpression &op)
      {
        using U = UnaryOperator;
        if(
          op.op == U::Preincrement || op.op == U::Postincrement ||
          op.op == U::Predecrement || op.op == U::Postdecrement)
          ctx.gap(at, "side effect in immediate assertion");
        visitor.visitDefault(op);
      }));

  auto symbol = new_property(kind, label, at);
  exprt condition;
  const auto local = ctx.recovery.property_scope();
  try
  {
    if(immediate)
    {
      if(
        !ctx.semantics.multi_clock && !ctx.semantics.four_state &&
        kind == AssertionKind::CoverProperty &&
        (!current.names.in_checker() || site != assertion_sitet::unguarded))
        ctx.gap(at, "immediate cover");
      condition =
        boolean(exprs.expression(immediate->cond), ctx.semantics.four_state);
    }
    else
    {
      condition =
        gated ? std::move(*gated)
              : property_condition(*concurrent, module_level, label.empty());
    }
  }
  catch(const lowering_gapt &e)
  {
    ctx.recovery.unsupported_property(symbol, kind, e);
    ctx.add(std::move(symbol));
    return verilog_statementt{ID_skip};
  }
  if(checker || ctx.semantics.multi_clock)
  {
    // RTL skips branches with a constant false guard. Reachable sites
    // replace these empty-attempt values during transition conversion.
    symbol.location.set_comment(
      checker ? "procedural checker with no enabled attempts"
              : "no enabled attempts");
    if(kind == AssertionKind::Assert)
      symbol.value = sva_always_exprt{true_exprt{}};
    else if(ctx.semantics.multi_clock && kind == AssertionKind::Assume)
      symbol.value = sva_assume_exprt{sva_always_exprt{true_exprt{}}};
    else
      symbol.value = sva_cover_exprt{false_exprt{}};
  }
  const auto id =
    kind == AssertionKind::Restrict        ? ID_verilog_restrict_property
    : kind == AssertionKind::CoverSequence ? ID_verilog_cover_sequence
    : kind == AssertionKind::CoverProperty
      ? (immediate ? ID_verilog_immediate_cover : ID_verilog_cover_property)
    : kind == AssertionKind::Assume
      ? (immediate ? ID_verilog_immediate_assume : ID_verilog_assume_property)
      : (immediate ? ID_verilog_immediate_assert : ID_verilog_assert_property);
  std::optional<deferred_reportt> report;
  if(ctx.semantics.multi_clock && immediate && immediate->isDeferred)
    report =
      immediate->isFinal ? deferred_reportt::FINAL : deferred_reportt::OBSERVED;
  auto item = property_statement(
    std::move(symbol), id, label, std::move(condition), report);
  if(module_level || label.empty())
    return item;
  verilog_label_statementt wrapper;
  wrapper.set(ID_base_name, label);
  wrapper.statement() = std::move(item);
  wrapper.add_source_location() = location(ctx.sources, at);
  return wrapper;
}

verilog_statementt sva_lowerert::property_statement(
  symbolt symbol,
  irep_idt id,
  const std::string &label,
  exprt condition,
  std::optional<deferred_reportt> report)
{
  verilog_assert_assume_cover_statementt item{id};
  if(report)
    set_deferred_report(item, *report);
  item.condition() = std::move(condition);
  if(id != ID_verilog_restrict_property)
    item.operands()[1] =
      verilog_statementt{ID_verilog_action_then, {verilog_statementt{ID_skip}}};
  item.identifier(symbol.name);
  if(!label.empty())
    item.base_name(label);
  item.add_source_location() = symbol.location;
  ctx.add(std::move(symbol));
  return item;
}

verilog_statementt sva_lowerert::procedural_checker(const Symbol &symbol)
{
  const auto at = symbol.location;
  const auto *instance = symbol.as_if<CheckerInstanceSymbol>();
  if(
    !instance || !instance->body.isProcedural || symbol.name.empty() ||
    !shared_clock(current.process_clock) ||
    ctx.compilation.getDefaultDisable(instance->body))
    ctx.gap(at, "unsupported procedural checker");
  ctx.check_attributes(symbol);
  for(const auto &port : instance->getPortConnections())
    if(
      port.formal.kind != SymbolKind::AssertionPort || !port.attributes.empty())
      ctx.gap(at, "unsupported procedural checker port");

  // Slang substitutes the input actuals. Keep the checker scope for names
  // and clock inference, but emit its checks here in the enclosing process.
  ctx.recovery.widen(at, "procedural checker");
  auto &names = current.names;
  const auto outer = names.scope;
  const auto length = names.prefix.size();
  names.scope = &instance->body;
  names.prefix += std::string(symbol.name) + ".";
  verilog_statementt result{ID_block};
  result.add_source_location() = location(ctx.sources, at);
  for(const auto &member : instance->body.members())
  {
    ctx.check_attributes(member);
    if(
      member.kind == SymbolKind::AssertionPort ||
      member.kind == SymbolKind::StatementBlock)
      continue;
    const auto *process = member.as_if<ProceduralBlockSymbol>();
    const auto *check = process ? module_assertion(*process) : nullptr;
    if(
      !check || (check->assertionKind != AssertionKind::Assert &&
                 check->assertionKind != AssertionKind::CoverProperty &&
                 check->assertionKind != AssertionKind::CoverSequence))
      ctx.gap(member.location, "unsupported procedural checker member");
    const auto *block = process->getBody().as_if<BlockStatement>();
    const auto label =
      block && block->blockSymbol ? std::string(block->blockSymbol->name) : "";
    result.operands().push_back(
      assertion(*check, label, assertion_sitet::procedural_checker));
  }
  names.prefix.resize(length);
  names.scope = outer;
  return result;
}

void sva_lowerert::assertion_item(const Statement &body, SourceLocation at)
{
  const auto *block = body.as_if<BlockStatement>();
  const auto &check = block ? block->body : body;
  const auto label =
    block && block->blockSymbol ? std::string(block->blockSymbol->name) : "";
  auto item = assertion(check, label, assertion_sitet::module);
  if(item.id() == ID_skip)
    return;
  if(check.as_if<ImmediateAssertionStatement>())
  {
    auto &wrapper =
      current.items.module_items().emplace_back(ID_verilog_assertion_item);
    wrapper.add_source_location() = location(ctx.sources, at);
    wrapper.add_to_operands(std::move(item));
  }
  else
    current.items.module_items().emplace_back().swap(item);
}
} // namespace slang_to_ebmc
