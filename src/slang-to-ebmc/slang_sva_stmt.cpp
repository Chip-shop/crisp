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
#include "slang_sva_cost.h"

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
  const bool assumption =
    kind == AssertionKind::Assume || kind == AssertionKind::Restrict;
  if(assumption)
    set_unsupported_assumption(symbol.type);
  if(
    !listing &&
    (assumption || !checked || checked->count(id2string(symbol.display_name()))))
    checked_gaps.push_back(gap);
  property_gaps.push_back(std::move(gap));
}

bool module_contextt::reset_domain(
  const indexed_designt &design,
  const Symbol *clock) const
{
  const auto it = design.process_clocks.find(names.module);
  if(it == design.process_clocks.end())
    return false;
  const auto &d = it->second;
  return d.reset_clock && d.reset_only &&
         (!d.plain || design.same_clock(d.plain, d.reset_clock)) &&
         (!clock || design.same_clock(clock, d.reset_clock));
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

// A single true alternative suffices. Keep only its port dependencies.
std::set<irep_idt>
sva_lowerert::reset_disables(const Expression &condition) const
{
  if(const auto *either = condition.as_if<BinaryExpression>();
     either && (either->op == BinaryOperator::LogicalOr ||
                either->op == BinaryOperator::BinaryOr))
  {
    auto left = reset_disables(either->left());
    return left.empty() ? reset_disables(either->right()) : left;
  }
  std::set<irep_idt> ports;
  if(ctx.scratch.resets.reset_value(condition, *current.names.scope, ports) != true)
    ports.clear();
  return ports;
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
    return disable_condition(pending, false, true);
  }
  catch(const lowering_gapt &error)
  {
    if(ctx.recovery.strict)
      throw;
    assertions.invalid_defaults.emplace(&pending, error);
    return {};
  }
}

namespace
{
// Slang shares analysis of identical instances. Look up the analyzed driver
// but follow the writer and port bindings of this particular occurrence.
struct disable_conet
{
  const sva_lowerert &sva;
  const indexed_designt &design = sva.ctx.design;
  const analysis::AnalysisManager &am = *sva.history_drivers;
  using boundst = assertion_statet::slicet;
  std::map<const InstanceBodySymbol *, std::map<const Symbol *, const Symbol *>>
    copies{};

  const Symbol *writer(const InstanceBodySymbol &body, const Symbol &source)
  {
    const auto *owner = source.getParentScope()->getContainingInstance();
    if(owner == &body)
      return &source;
    if(!owner || driver_scope(body, am) != owner)
      return nullptr;
    auto [it, fresh] = copies.try_emplace(&body);
    if(fresh)
    {
      // Pair members in elaboration order, including repeated generate
      // iterations with identical syntax. Do not descend into instances.
      auto pair = [&](auto &&self, const Scope &a, const Scope &b) -> void
      {
        auto other = b.members().begin();
        for(const auto &member : a.members())
        {
          if(
            other == b.members().end() || other->kind != member.kind ||
            other->getSyntax() != member.getSyntax())
            return;
          if(
            member.kind == SymbolKind::GenerateBlock ||
            member.kind == SymbolKind::GenerateBlockArray)
            self(self, member.as<Scope>(), other->as<Scope>());
          else
            it->second.emplace(&member, &*other);
          ++other;
        }
      };
      pair(pair, *owner, body);
    }
    const auto found = it->second.find(&source);
    return found == it->second.end() ? nullptr : found->second;
  }

  // The RHS of a register update reads the pre-edge image. Stop there,
  // after checking every store to this target, including the reset arm.
  bool storage(const ProceduralBlockSymbol &p, const ValueSymbol &signal) const
  {
    const auto *t = p.getBody().as_if<TimedStatement>();
    if(
      !t || (p.procedureKind != ProceduralBlockKind::Always &&
             p.procedureKind != ProceduralBlockKind::AlwaysFF))
      return false;
    const auto reset = async_reset(*t);
    const auto *clock = reset ? reset->clock : process_edge(t->timing);
    if(
      !clock || !design.canonical(clock) || !sva.shared_clock(clock) ||
      (reset && std::any_of(
                  reset->resets.begin(),
                  reset->resets.end(),
                  [&](const auto *r)
                  { return !design.steady_inputs.contains(r); })))
      return false;
    EvalContext eval{p};
    auto check = [&](auto &&self, const Statement &s, bool &writes) -> bool
    {
      if(const auto *b = s.as_if<BlockStatement>())
        return b->blockKind == StatementBlockKind::Sequential &&
               self(self, b->body, writes);
      if(const auto *l = s.as_if<StatementList>())
      {
        // Independent registers can share a block. Do not infer priority
        // between sequential writes to the same register.
        for(const auto *item : l->list)
        {
          bool store = false;
          if(!self(self, *item, store) || (store && writes))
            return false;
          writes |= store;
        }
        return true;
      }
      if(const auto *c = s.as_if<ConditionalStatement>())
      {
        bool other = false;
        if(
          c->conditions.size() != 1 || c->conditions[0].pattern ||
          has_effect(*c->conditions[0].expr, false) ||
          !self(self, c->ifTrue, writes) ||
          (c->ifFalse && !self(self, *c->ifFalse, other)))
          return false;
        writes |= other;
        return true;
      }
      const auto *stmt = s.as_if<ExpressionStatement>();
      const auto *a = stmt ? stmt->expr.as_if<AssignmentExpression>() : nullptr;
      if(
        !a || !a->isNonBlocking() || a->op || a->timingControl ||
        has_effect(a->right(), false))
        return false;
      const ValuePath path(a->left(), eval);
      writes |= path.rootSymbol() == &signal;
      return path.rootExpr->kind == ExpressionKind::NamedValue &&
             static_part(path, sva.ctx.scratch);
    };
    bool writes = false;
    return check(check, t->stmt, writes) && writes;
  }

  bool expression(const Expression &e, const Symbol &scope, boundst bits)
  {
    if(has_effect(e, false))
      return false;
    bool valid = true;
    e.visit(makeVisitor([&](auto &v, const CallExpression &call)
    {
      const auto name = call.getSubroutineName();
      valid &= call.isSystemCall() &&
               (name == "$signed" || name == "$unsigned");
      v.visitDefault(call);
    }));
    EvalContext eval{scope};
    ValuePath::visitPaths(e, eval, [&](const ValuePath &path)
    {
      if(!valid || !path.rootSymbol())
        return;
      if(!path.lsp)
        valid = false;
      else
      {
        auto range = path.lspBounds;
        // Carry a slice through a direct port binding or wire alias.
        if(
          path.fullExpr == &e && path.isFullyStatic() &&
          bits.second <= range.second - range.first)
          range = {range.first + bits.first, range.first + bits.second};
        valid = driven(*path.rootSymbol(), range);
      }
    });
    return valid;
  }

  bool source(
    const ValueSymbol &signal,
    const InstanceBodySymbol &body,
    const analysis::ValueDriver &driver,
    boundst bits)
  {
    if(driver.isInputPort())
    {
      const auto *port = signal.getFirstPortBackref();
      if(
        !port || port->getNextBackreference() ||
        port->port->direction != ArgumentDirection::In ||
        port->port->getInternalExpr() || body.parentInstance->isTopLevel())
        return false;
      const auto *binding = body.parentInstance->getPortConnection(*port->port);
      const auto *e = binding ? binding->getExpression() : nullptr;
      return e && expression(*e, *body.parentInstance, bits);
    }
    const auto *w = writer(body, *driver.containingSymbol);
    if(!w)
      return false;
    if(const auto *child = w->as_if<InstanceSymbol>())
    {
      if(!driver.flags.has(analysis::DriverFlags::OutputPort))
        return false;
      EvalContext eval{*child};
      for(const auto *binding : child->getPortConnections())
      {
        const auto *port = binding->port.as_if<PortSymbol>();
        const auto *actual = port_expression(*binding);
        if(!port || port->direction != ArgumentDirection::Out || !actual)
          continue;
        const ValuePath path(*actual, eval);
        if(
          path.rootSymbol() != &signal || !path.isFullyStatic() ||
          path.lspBounds != driver.getBounds())
          continue;
        if(const auto *internal = port->getInternalExpr())
          return expression(*internal, child->body, bits);
        const auto *value = port->internalSymbol
                              ? port->internalSymbol->as_if<ValueSymbol>()
                              : nullptr;
        return value && driven(*value, bits);
      }
      return false;
    }
    const AssignmentExpression *a = nullptr;
    if(const auto *p = w->as_if<ProceduralBlockSymbol>())
    {
      if(p->procedureKind != ProceduralBlockKind::AlwaysComb)
        return storage(*p, signal);
      const auto &stmt = p->getBody();
      const auto *block = stmt.as_if<BlockStatement>();
      if(block && block->blockKind != StatementBlockKind::Sequential)
        return false;
      const auto *s = (block ? block->body : stmt).as_if<ExpressionStatement>();
      a = s ? s->expr.as_if<AssignmentExpression>() : nullptr;
    }
    else if(
      const auto *c = w->as_if<ContinuousAssignSymbol>(); c && !c->getDelay())
      a = c->getAssignment().as_if<AssignmentExpression>();
    if(!a || a->op || a->timingControl || a->isNonBlocking())
      return false;
    EvalContext eval{*w};
    const ValuePath path(a->left(), eval);
    return path.rootSymbol() == &signal && static_part(path, sva.ctx.scratch) &&
           path.lspBounds == driver.getBounds() &&
           expression(a->right(), *w, bits);
  }

  bool driven(const ValueSymbol &signal, boundst bits)
  {
    if(
      signal.kind == SymbolKind::Parameter ||
      signal.kind == SymbolKind::EnumValue ||
      design.steady_inputs.contains(&signal) ||
      design.top_inputs.contains(&signal))
      return true;
    if(
      !signal.getType().isIntegral() || signal.isConnectedToRefPort() ||
      bits.second >= signal.getType().getBitWidth())
      return false;
    // Until every driver succeeds an entry is visiting. Revisiting that
    // slice via another instance is still a combinational loop.
    auto &verified = sva.assertions.disable_drivers[&signal];
    auto [it, fresh] = verified.emplace(bits, false);
    if(!fresh)
      return it->second;
    const auto *scope = signal.getParentScope();
    const auto *body = scope->getContainingInstance();
    const auto *checked = driver_scope(*scope, am);
    if(!body || !checked)
      return false;
    const auto *same = checked == scope ? &signal : checked->find(signal.name);
    const auto *value = same ? same->as_if<ValueSymbol>() : nullptr;
    if(!value || (value != &signal && !am.getDrivers(signal).empty()))
      return false;
    if(
      const auto *var = signal.as_if<VariableSymbol>();
      var && var->flags.has(VariableFlags::Const) && var->getInitializer())
    {
      EvalContext eval{signal};
      const auto &init = *var->getInitializer();
      it->second = am.getDrivers(*value).empty() && !has_effect(init, false) &&
                   init.eval(eval).isInteger();
      return it->second;
    }
    if(signal.kind == SymbolKind::Net && signal.getInitializer())
    {
      if(!clock_passt::wire_initializer(*value, am))
        return false;
      it->second = expression(*signal.getInitializer(), signal, bits);
      return it->second;
    }
    // Slang returns drivers in increasing physical bit order. Each must
    // start exactly where the preceding intersection stopped.
    uint64_t next = bits.first;
    for(const auto *driver : am.getDrivers(*value))
    {
      if(driver->flags.has(analysis::DriverFlags::Initializer))
        continue;
      const auto [lo, hi] = driver->getBounds();
      if(hi < bits.first || lo > bits.second)
        continue;
      const auto first = std::max(bits.first, lo);
      const auto last = std::min(bits.second, hi);
      if(
        first != next || !static_part(driver->path, sva.ctx.scratch) ||
        !source(signal, *body, *driver, {first - lo, last - lo}))
        return false;
      next = last + 1;
    }
    it->second = next == bits.second + 1;
    return it->second;
  }
};
} // namespace

exprt sva_lowerert::disable_condition(
  const Expression &e,
  bool bound_input,
  bool settle) const
{
  // An automatic identity function of one top input is the input itself.
  // Purity alone would still allow reads of state hidden in the body.
  if(const auto *call = e.as_if<CallExpression>();
     call && !call->isSystemCall() && !call->thisClass() &&
     call->arguments().size() == 1 && ctx.scratch.pure_call(*call))
  {
    const auto &sub = *std::get<const SubroutineSymbol *>(call->subroutine);
    const auto *arg = call->arguments()[0]->as_if<NamedValueExpression>();
    const auto *stmt = sub.getBody().as_if<ExpressionStatement>();
    const auto *assign =
      stmt ? stmt->expr.as_if<AssignmentExpression>() : nullptr;
    const auto *lhs =
      assign ? assign->left().as_if<NamedValueExpression>() : nullptr;
    const auto *rhs =
      assign ? assign->right().as_if<NamedValueExpression>() : nullptr;
    if(
      arg && ctx.design.top_inputs.contains(&arg->symbol) &&
      sub.defaultLifetime == VariableLifetime::Automatic &&
      sub.getArguments().size() == 1 && lhs && rhs && !assign->op &&
      assign->isBlocking() && !assign->timingControl &&
      &lhs->symbol == sub.returnValVar &&
      &rhs->symbol == sub.getArguments()[0] &&
      arg->type->isMatching(*call->type))
      return disable_condition(*arg, bound_input, settle);
  }
  std::optional<disable_conet> cone;
  if(
    settle && history_drivers && !ctx.semantics.four_state &&
    !ctx.semantics.multi_clock && !ctx.design.clocks)
    cone.emplace(*this);
  const auto driven = [&](const ValueSymbol &signal)
  {
    return cone && signal.getType().isIntegral() &&
           cone->driven(signal, {0, signal.getType().getBitWidth() - 1});
  };
  const auto steady = [&](const Symbol &symbol)
  {
    const auto it = ctx.identifiers.find(&symbol);
    if(it == ctx.identifiers.end() || !ctx.design.steady_inputs.count(&symbol))
      return false;
    const auto &input = ctx.symbols.lookup_ref(it->second);
    return input.is_input && !input.is_output;
  };
  const auto select = [&](auto &visitor, const auto &expr)
  {
    if(cone && !has_effect(expr, false))
    {
      EvalContext eval{current.names.scope->asSymbol()};
      const ValuePath path(expr, eval);
      if(
        path.rootSymbol() && path.isFullyStatic() &&
        cone->driven(*path.rootSymbol(), path.lspBounds))
        return;
    }
    visitor.visitDefault(expr);
  };
  e.visit(makeVisitor(
    [&](auto &v, const ElementSelectExpression &s) { select(v, s); },
    [&](auto &v, const RangeSelectExpression &s) { select(v, s); },
    [&](auto &, const NamedValueExpression &ref)
    {
      if(ref.symbol.kind == SymbolKind::Parameter || steady(ref.symbol))
        return;
      const auto it = ctx.identifiers.find(&ref.symbol);
      if(
        !cone && (current.names.top || bound_input) &&
        (!bound_input || ctx.design.input_origins.contains(&ref.symbol)) &&
        it != ctx.identifiers.end() &&
        ctx.symbols.lookup_ref(it->second).is_input &&
        !ctx.symbols.lookup_ref(it->second).is_output)
        return;
      if(!driven(ref.symbol))
        ctx.timing_gap(ref.sourceRange.start(), "state-dependent disable iff");
    },
    [&](auto &, const HierarchicalValueExpression &ref)
    {
      if(!steady(ref.symbol) && !driven(ref.symbol))
        ctx.gap(ref.sourceRange.start(), "hierarchical disable iff");
    },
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
  auto &samples = assertions.samples;
  samples.unsampled = true;
  const ScopeGuard restore([&] { samples.unsampled = false; });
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
      value = from_integer(ticks, integer_typet{});
    else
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
      return integer_typet{};
    };
    const auto type = operand_type(*bin.left);
    if(
      type.id() != ID_signedbv || to_signedbv_type(type).get_width() != 32 ||
      operand_type(*bin.right) != type)
      value = from_integer(ticks, integer_typet{});
    else
      value = from_integer(ticks, type);
  }
  else
    value = from_integer(ticks, integer_typet{});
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
    !range.max && range.min <= 1 && written &&
    rep.kind == SequenceRepetition::Consecutive &&
    operand.id() == ID_sva_boolean && assertions.samples.monitor)
  {
    if(!written->selector && written->op.kind == parsing::TokenKind::Star)
      return sva_sequence_repetition_star_exprt{std::move(operand)};
    const auto *bounds =
      written->selector ? written->selector->as_if<syntax::RangeSelectSyntax>()
                        : nullptr;
    if(
      bounds &&
      bounds->left->kind == syntax::SyntaxKind::IntegerLiteralExpression &&
      bounds->right->getFirstToken().kind == parsing::TokenKind::Dollar)
      return sva_sequence_repetition_star_exprt{
        std::move(operand),
        from_integer(range.min, integer_typet{}),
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
  const auto excessive = [&]()
  { ctx.gap(at, "repetition expansion exceeds 4096 terms"); };
  const auto check = [&](const sequence_costt &c)
  {
    if(c.excessive())
      excessive();
    return c;
  };
  const auto repetition = [&](auto &&visit, const exprt &e) -> sequence_costt
  {
    const auto &rep = to_sva_sequence_repetition_star_expr(e);
    if(!rep.repetitions_given() || rep.is_unbounded())
    {
      // A Boolean star is bounded at matching time by the remaining frames.
      const bool empty = !rep.repetitions_given() || rep.from() == 0;
      return {1, 1, expansion_limit, empty, 1};
    }
    const auto lo = numeric_cast_v<std::size_t>(
      rep.is_range() ? rep.from() : rep.repetitions());
    const auto hi = rep.is_range() ? numeric_cast_v<std::size_t>(rep.to()) : lo;
    if(hi > expansion_limit)
      excessive();
    const auto child = visit(visit, rep.op());
    if(trigger && child.matches > 1)
      ctx.gap(at, "repeated sequence with multiple matches");
    if(child.unbounded)
      excessive();
    if(child.has_empty)
      ctx.gap(at, "repeated sequence with empty match");
    return check(child.repeated(lo, hi));
  };
  const auto visit = [&](auto &&self, const exprt &e) -> sequence_costt
  {
    if(e.id() == ID_sva_sequence_property_instance)
      return self(
        self, to_sva_sequence_property_instance_expr(e).declaration().cond());
    if(e.id() == ID_sva_case)
    {
      // Case items live in an untyped list, outside the ordinary operand walk.
      sequence_costt total{0, 0, 0};
      for(const auto &item : to_sva_case_expr(e).case_items())
      {
        auto arm = self(self, item.result());
        if(arm.unbounded)
          excessive();
        arm.terms = std::max<std::size_t>(1, arm.terms);
        total.add(arm, true);
        check(total);
      }
      return total;
    }
    if(e.id() == ID_sva_boolean)
      return sequence_costt::boolean();
    if(
      e.id() == ID_sva_sequence_goto_repetition ||
      e.id() == ID_sva_sequence_non_consecutive_repetition)
      return check(sequence_costt::nonconsecutive(numeric_cast_v<std::size_t>(
        to_sva_sequence_repetition_expr(e).repetitions())));
    if(e.id() == ID_sva_sequence_repetition_star)
      return repetition(self, e);

    sequence_costt result;
    const bool choice = e.id() == ID_sva_or;
    const bool concatenation = e.id() == ID_sva_cycle_delay;
    if(choice)
      result.matches = 0;
    for(const auto &op : e.operands())
      if(
        op.type().id() == ID_verilog_sva_sequence ||
        op.type().id() == ID_verilog_sva_property)
      {
        result.add(self(self, op), choice, concatenation);
        check(result);
      }
    if(concatenation)
    {
      const auto &delay = to_sva_cycle_delay_expr(e);
      const auto lo = numeric_cast_v<std::size_t>(delay.from());
      auto hi = lo;
      if(delay.is_range())
      {
        if(result.has_empty)
          ctx.gap(at, "empty sequence in ranged delay");
        hi = numeric_cast_v<std::size_t>(delay.to());
        result.matches = saturated_product(result.matches, hi - lo + 1);
      }
      result.delay(hi, delay.lhs().is_not_nil());
    }
    if(e.id() == ID_sva_sequence_within)
      result.within();
    check(result);
    // Allow at most quadratic endpoint enumeration. Keep stars out of
    // constructs that multiply alternatives or duplicate the sequence.
    if(result.unbounded > 2 || (result.unbounded && result.matches != 1))
      excessive();
    if(e.id() == ID_sva_sequence_first_match && result.has_empty)
      ctx.gap(at, "empty sequence in first_match");
    return result;
  };
  const auto size = visit(visit, property);
  if(
    trigger &&
    (size.unbounded || size.has_empty || size.span > expansion_limit ||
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

// Diagnostics name a property by its written form.
static void set_written_source(exprt &property, const AssertionExpr &written)
{
  if(!written.syntax)
    return;
  auto source = written.syntax->toString();
  std::replace(source.begin(), source.end(), '\n', ' ');
  set_property_source(property, source);
}

// ##n and ##[m:n] between the elements of a sequence.
exprt sva_lowerert::sequence_concatenation(
  const SequenceConcatExpr &concat,
  AssertionKind kind,
  SourceLocation at) const
{
  exprt lhs = nil_exprt{};
  for(const auto &element : concat.elements)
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
  return lhs;
}

// The operands of and, or, intersect, within and throughout are sequences.
// Property-level and/or are not sequence composition. Require a sequence
// on each side, except for the Boolean guard of throughout.
std::optional<exprt> sva_lowerert::sequence_composition(
  const BinaryAssertionExpr &binary,
  AssertionKind kind,
  SourceLocation at) const
{
  using B = BinaryAssertionOperator;
  const auto id = binary.op == B::And          ? ID_sva_and
                  : binary.op == B::Or         ? ID_sva_or
                  : binary.op == B::Intersect  ? ID_sva_sequence_intersect
                  : binary.op == B::Within     ? ID_sva_sequence_within
                  : binary.op == B::Throughout ? ID_sva_sequence_throughout
                                               : irep_idt{};
  if(id.empty())
    return {};
  const bool throughout = binary.op == B::Throughout;
  auto lhs = assertion_expr(binary.left, kind, !throughout);
  if(throughout && lhs.type().id() != ID_bool)
    ctx.gap(at, "non-Boolean throughout guard");
  auto rhs = assertion_expr(binary.right, kind, true);
  return node(
    id, verilog_sva_sequence_typet{}, {std::move(lhs), std::move(rhs)});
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
    return finish(sequence_concatenation(*concat, kind, at));
  if(const auto *binary = a.as_if<BinaryAssertionExpr>())
  {
    using B = BinaryAssertionOperator;
    if(auto composed = sequence_composition(*binary, kind, at))
      return finish(std::move(*composed));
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

// A concurrent assertion in event slots (--slang-clock-mode multi). Keep
// each atom's local event through hierarchy binding. Only the leading event
// launches an attempt and is qualified by a procedural site guard.
struct sva_lowerert::clocked_propertyt
{
  sva_lowerert &sva;
  SourceLocation at;
  bool module_level;

  const lowering_contextt &ctx = sva.ctx;
  // The sampling events of the first and the latest atom.
  exprt first = nil_exprt{}, last = nil_exprt{};
  const Expression *disable = nullptr;
  bool implication = false, abort = false;
  exprt scope_edge = nil_exprt{}, explicit_edge = nil_exprt{};

  // `delay` ticks lead to the item from the previous atom, written as a
  // range if `range`.
  exprt lower(const AssertionExpr &, exprt edge, unsigned delay, bool range);
  exprt concatenation(
    const SequenceConcatExpr &,
    const exprt &edge,
    unsigned delay,
    bool range,
    SourceLocation);
  void atom(const exprt &edge, unsigned delay, bool range, SourceLocation);
  exprt predicate(const Expression &, const exprt &edge, bool control) const;
};

exprt sva_lowerert::clocked_propertyt::predicate(
  const Expression &e,
  const exprt &edge,
  bool control) const
{
  if(has_effect(e, false, &ctx.scratch, true))
    ctx.gap(e.sourceRange.start(), "effectful assertion operand");
  auto &samples = sva.assertions.samples;
  samples.edge = &edge;
  samples.control = control;
  const ScopeGuard restore(
    [&]
    {
      samples.edge = nullptr;
      samples.control = false;
    });
  return boolean(sva.exprs.expression(e), ctx.semantics.four_state);
}

// Record the sampling event of an atom.
void sva_lowerert::clocked_propertyt::atom(
  const exprt &edge,
  unsigned delay,
  bool range,
  SourceLocation loc)
{
  if(edge.is_nil())
    ctx.gap(loc, "missing sampling event");
  if(first.is_nil())
  {
    if(!module_level && edge != *sva.current.process_event)
      ctx.timing_gap(loc, "conflicting assertion clocks");
    first = edge;
  }
  else if(edge != last && (delay > 1 || range))
    ctx.gap(loc, "cross-clock delay requires ##0 or ##1");
  last = edge;
  explicit_edge.make_nil();
  if(abort && scope_edge.is_nil())
    scope_edge = edge;
}

exprt sva_lowerert::clocked_propertyt::concatenation(
  const SequenceConcatExpr &sequence,
  const exprt &edge,
  unsigned delay,
  bool range,
  SourceLocation loc)
{
  exprt lhs = nil_exprt{};
  for(const auto &part : sequence.elements)
  {
    const auto start = part.delayRange.start();
    if(!start)
    {
      lhs = lower(*part.sequence, edge, delay, range);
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
      atom(edge, delay, range, loc);
      lhs = node(ID_verilog_clocked, bool_typet{}, {edge, true_exprt{}});
    }
    auto written = ctx.design.delays.find(start);
    const bool ranged =
      written != ctx.design.delays.end() && written->second->range;
    auto rhs = lower(*part.sequence, edge, ticks, ranged);
    lhs = sva_cycle_delay_exprt{
      std::move(lhs), from_integer(ticks, integer_typet{}), std::move(rhs)};
  }
  return lhs;
}

exprt sva_lowerert::clocked_propertyt::lower(
  const AssertionExpr &item,
  exprt edge,
  unsigned delay,
  bool range)
{
  const auto loc = item.syntax ? item.syntax->sourceRange().start() : at;
  if(const auto *clock = item.as_if<ClockingAssertionExpr>())
  {
    if(!inferred_clock(*clock))
    {
      edge = sva.exprs.sampling_edge(clock->clocking);
      if(explicit_edge.is_not_nil() && explicit_edge != edge)
        ctx.timing_gap(loc, "conflicting assertion clocks");
      explicit_edge = edge;
    }
    return lower(clock->expr, edge, delay, range);
  }
  if(const auto *d = item.as_if<DisableIffAssertionExpr>())
  {
    if(disable || first.is_not_nil() || abort)
      ctx.gap(loc, "nested disable iff in --slang-multi-clock");
    disable = &d->condition;
    return lower(d->expr, edge, delay, range);
  }
  if(const auto *s = item.as_if<SimpleAssertionExpr>(); s && !s->repetition)
  {
    if(const auto *call = s->expr.as_if<AssertionInstanceExpression>())
    {
      if(!call->localVars.empty())
        ctx.gap(loc, "assertion locals in --slang-multi-clock");
      return lower(call->body, edge, delay, range);
    }
    atom(edge, delay, range, loc);
    return node(
      ID_verilog_clocked,
      bool_typet{},
      {edge, predicate(s->expr, edge, false)});
  }
  if(const auto *sequence = item.as_if<SequenceConcatExpr>())
    if(auto lhs = concatenation(*sequence, edge, delay, range, loc);
       lhs.is_not_nil())
      return lhs;
  using B = BinaryAssertionOperator;
  if(const auto *b = item.as_if<BinaryAssertionExpr>();
     b && !implication &&
     (b->op == B::OverlappedImplication ||
      b->op == B::NonOverlappedImplication))
  {
    implication = true;
    auto lhs = lower(b->left, edge, delay, range);
    auto rhs =
      lower(b->right, edge, b->op == B::NonOverlappedImplication, false);
    if(b->op == B::OverlappedImplication)
      return sva_overlapped_implication_exprt{std::move(lhs), std::move(rhs)};
    return sva_non_overlapped_implication_exprt{std::move(lhs), std::move(rhs)};
  }
  if(const auto *op = item.as_if<AbortAssertionExpr>(); op && !abort)
  {
    abort = true;
    auto operand = lower(op->expr, edge, delay, range);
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
}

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

  exprt edge = module_level ? nil_exprt{} : *current.process_event;
  if(module_level)
    if(
      const auto *block =
        ctx.compilation.getDefaultClocking(*current.names.scope))
      edge = exprs.sampling_edge(block->as<ClockingBlockSymbol>().getEvent());
  clocked_propertyt property{*this, at, module_level};
  auto body = property.lower(a.propertySpec, edge, 0, false);
  const auto &first = property.first;
  const auto *disable = property.disable;
  if(!disable)
    disable = ctx.compilation.getDefaultDisable(*current.names.scope);
  auto result = node(ID_verilog_clocked, bool_typet{}, {first, body});
  if(disable)
    result.add_to_operands(property.predicate(*disable, first, true));
  result.add_source_location() = location(ctx.sources, at);
  set_written_source(result, a.propertySpec);
  return result;
}

// A concurrent assertion of the cycle model, taken apart, with the facts
// that the checks before its lowering establish.
struct sva_lowerert::propertyt
{
  SourceLocation at;
  AssertionKind kind;
  bool module_level;
  const ClockingAssertionExpr *timing;
  const DisableIffAssertionExpr *disable; // its own
  const Expression *fallback;             // the default disable iff in scope
  bool inherited;                         // the default one applies
  const AssertionExpr &body;

  const Symbol *clock = nullptr;
  bool contract_root = false; // observes the root of a clock contract
  // The gated clock of the property, high in the cycles that it samples
  std::optional<exprt> gate{};
  bool checker_clock = false; // in a checker, on the clock of all processes
  bool flat = false;          // clocked and never disabled, in a flat design
  bool shared_cover = false;  // a cover on the clock of all processes
  // On the clock of all processes, with a disable condition that reads bound
  // inputs or, in a child, with none.
  bool bound_input = false;
  // The body as a single expression. In a dual, not strong(expression), the
  // operand is that expression.
  const SimpleAssertionExpr *simple = body.as_if<SimpleAssertionExpr>();
  bool dual = false;
  bool sampled = false; // calls a sampled-value function
  std::vector<const CallExpression *> triggers{};

  bool cover() const
  {
    return kind == AssertionKind::CoverSequence ||
           kind == AssertionKind::CoverProperty;
  }
  bool checked() const
  {
    return kind == AssertionKind::Assert || kind == AssertionKind::Assume;
  }
  bool disabled() const
  {
    return disable || inherited;
  }
  std::string description() const
  {
    return "property " + std::string(toString(kind));
  }
};

namespace
{
// Whether a top-level monitor observes only the same binary RTL signals as a
// flat assertion whose events share its clock. The operators are checked too:
// e.g., a case comparison could still distinguish an explicit X.
struct two_state_monitort : ASTVisitor<two_state_monitort, VisitFlags::AllGood>
{
  const lowering_contextt &ctx;
  const module_contextt &current;
  const analysis::AnalysisManager *drivers;
  const bool bound_input;
  const bool child_monitor = bound_input && !current.names.top;
  const bool monitor =
    (current.names.top || child_monitor) && !ctx.design.process_clocks.empty();
  bool checking_wire = false;
  bool ok = true;

  two_state_monitort(
    const lowering_contextt &ctx,
    const module_contextt &current,
    const analysis::AnalysisManager *drivers,
    bool bound_input)
    : ctx(ctx), current(current), drivers(drivers), bound_input(bound_input)
  {
  }

  std::optional<int64_t> folded_int(const Expression &e) const
  {
    EvalContext context(current.names.scope->asSymbol());
    const auto value = e.eval(context);
    if(!value.isInteger() || value.integer().hasUnknown())
      return {};
    const auto result = value.integer().as<int64_t>();
    if(!result || (!value.integer().isSigned() && *result < 0))
      return {};
    return result;
  }

  void event(const TimingControl &t)
  {
    const auto *s = ctx.design.canonical(process_edge(t));
    ok &= s && ctx.design.assertion_clocks.count(s) != 0;
  }

  bool signal(const ValueSymbol &s) const
  {
    return monitor &&
           (s.kind == SymbolKind::Variable || s.kind == SymbolKind::Net) &&
           (s.getParentScope()->asSymbol().kind == SymbolKind::InstanceBody ||
            (bound_input && s.getParentScope()->asSymbol().kind ==
                              SymbolKind::GenerateBlock)) &&
           ctx.identifiers.contains(&s);
  }

  void handle(const ClockingAssertionExpr &c)
  {
    event(c.clocking);
    c.expr.visit(*this);
  }

  void handle(const ClockingEventExpression &e)
  {
    event(e.timingControl);
  }

  // named_call checks the disable condition against the input ports.
  void handle(const DisableIffAssertionExpr &d)
  {
    ok &= current.names.top;
    d.expr.visit(*this);
  }

  // Backstop: every unlisted expression node keeps E104's type veto.
  template <typename T>
  requires std::is_base_of_v<Expression, T> void handle(const T &e)
  {
    ok &= !e.type->isFourState();
    visitDefault(e);
  }

  // A checked clock hierarchy may also read a directly initialized
  // top wire. Apply the same two-state proof to its sole driver, with
  // no recursion through further initialized nets.
  void handle(const NamedValueExpression &e)
  {
    if(
      !e.type->isFourState() || ctx.design.top_inputs.count(&e.symbol) ||
      e.symbol.kind == SymbolKind::LocalAssertionVar ||
      (monitor && e.symbol.kind == SymbolKind::EnumValue && folded_int(e)) ||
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
          : drivers         ? clock_passt::wire_initializer(e.symbol, *drivers)
                            : nullptr)
      {
        checking_wire = true;
        init->visit(*this);
        checking_wire = false;
        return;
      }
    ok = false;
  }

  void handle(const HierarchicalValueExpression &e)
  {
    ok &=
      (monitor && e.symbol.kind == SymbolKind::EnumValue && folded_int(e)) ||
      (interface_member(e.symbol) && !e.type->isFourState()) ||
      (signal(e.symbol) && !e.ref.isUpward() && !e.ref.isViaIfacePort());
  }

  void handle(const MemberAccessExpression &e)
  {
    if(bound_input && folded_int(e))
      return; // A known field of a parameter that has X bits elsewhere
    ok &= monitor && e.member.kind == SymbolKind::Field;
    e.value().visit(*this);
  }

  void handle(const ArbitrarySymbolExpression &)
  {
    ok = false;
  }

  void handle(const IntegerLiteral &l)
  {
    ok &= !l.getValue().hasUnknown();
  }

  void handle(const UnbasedUnsizedIntegerLiteral &l)
  {
    ok &= !l.getLiteralValue().isUnknown();
  }

  void handle(const UnaryExpression &u)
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
    u.operand().visit(*this);
  }

  void handle(const BinaryExpression &b)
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
    b.left().visit(*this);
    b.right().visit(*this);
  }

  void handle(const ConversionExpression &c)
  {
    // Integral conversions (including logic'(x)) follow their operand.
    ok &= c.type->isIntegral();
    c.operand().visit(*this);
  }

  void handle(const ConcatenationExpression &c)
  {
    for(const auto *op : c.operands())
      op->visit(*this);
  }

  void handle(const ReplicationExpression &r)
  {
    const auto count = folded_int(r.count());
    ok &= count && *count > 0;
    r.count().visit(*this);
    r.concat().visit(*this);
  }

  void handle(const ConditionalExpression &c)
  {
    ok &= c.conditions.size() == 1 && !c.conditions.front().pattern;
    visitDefault(c);
  }

  // Every item is a value or a range of values without X or Z bits.
  void handle(const InsideExpression &e)
  {
    ok &= monitor;
    e.left().visit(*this);
    for(const auto *item : e.rangeList())
      if(const auto *range = item->as_if<ValueRangeExpression>())
      {
        range->left().visit(*this);
        range->right().visit(*this);
      }
      else
        item->visit(*this);
  }

  void handle(const ElementSelectExpression &s)
  {
    if(s.type->isFourState())
    {
      const auto idx = folded_int(s.selector());
      const bool vec = s.value().type->isPackedArray() ||
                       s.value().type->isPredefinedInteger() ||
                       (monitor && s.value().type->getCanonicalType().kind ==
                                     SymbolKind::FixedSizeUnpackedArrayType);
      if(!vec)
        ok = false;
      else
      {
        const auto range = s.value().type->getFixedRange();
        // An out-of-bounds dynamic read takes a free value.
        ok &= idx ? *idx >= range.lower() && *idx <= range.upper()
                  : bound_input;
      }
    }
    s.value().visit(*this);
    s.selector().visit(*this);
  }

  void handle(const RangeSelectExpression &s)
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
          const bool up = s.getSelectionKind() == RangeSelectionKind::IndexedUp;
          ok &=
            *right > 0 && in_bounds(*left) &&
            *right - 1 <= (up ? range.upper() - *left : *left - range.lower());
        }
      }
    }
    s.value().visit(*this);
    s.left().visit(*this);
    s.right().visit(*this);
  }

  void handle(const AssignmentExpression &a)
  {
    ok &= !a.isCompound() && !a.isNonBlocking();
    a.left().visit(*this);
    a.right().visit(*this);
  }

  void handle(const CallExpression &c)
  {
    const auto function = c.isSystemCall()
                            ? system_function(c.getSubroutineName())
                            : system_functiont::unknown;
    if(!c.isSystemCall() && monitor && ctx.scratch.pure_call(c))
    {
      visitDefault(c);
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
          arg->visit(*this);
      }
      return;
    }
    if(function == system_functiont::signedness_cast)
    {
      // Like a conversion, a cast follows its operand.
      visitDefault(c);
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
      else if(
        name == "$isunknown" ||
        (child_monitor && (name == "$onehot" || name == "$onehot0" ||
                           name == "$countones")))
        // The lowering rejects $isunknown of a value that can be unknown.
        c.arguments()[0]->visit(*this);
      else if(c.arguments()[0]->type->isFourState())
        ok &= name == "$clog2" && folded_int(c).has_value();
      else
        c.arguments()[0]->visit(*this);
      return;
    }
    ok &= !c.type->isFourState() && folded_int(c).has_value();
  }

  void handle(const AssertionInstanceExpression &call)
  {
    // Locals hold values from the checked initializers and match assignments.
    // Slang visits both with the expanded body, including every capture RHS.
    for(const auto *var : call.localVars)
      ok &= var->getType().isIntegral();
    visitDefault(call);
  }
};
} // namespace

// Each operand is observed independently in a four-state design. Only a
// definite true antecedent starts an implication attempt.
static bool four_state_fragment(const AssertionExpr &body)
{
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
  return atom(body) || implication || negation;
}

void sva_lowerert::reject_invalid_default(const Expression *fallback) const
{
  auto rejected = assertions.invalid_defaults.find(fallback);
  if(rejected != assertions.invalid_defaults.end())
    throw rejected->second;
}

const Symbol *sva_lowerert::property_clock(propertyt &p)
{
  const Symbol *clock = current.process_clock;
  const auto *process = exprs.procedure.process;
  const auto *timed = !p.module_level && process
                        ? process->getBody().as_if<TimedStatement>()
                        : nullptr;
  const auto *event = p.timing ? &p.timing->clocking : nullptr;
  if(timed && !event)
    event = &timed->timing;
  if(event && !clocking_reference(*event))
  {
    const auto *edge = event->as_if<SignalEventControl>();
    if(ctx.design.gated(*event))
      p.gate = boolean(exprs.expression(edge->expr));
    else if(edge && ctx.design.clocks && ctx.design.clocks->has_contract())
    {
      auto id = ctx.design.clocks->gated_clock_enable(edge->expr);
      if(!id.empty())
        p.gate = symbol_exprt{id, bool_typet{}};
    }
    if(p.gate)
    {
      clock = process_edge(*event);
      if(
        !clock || ctx.semantics.four_state || !history_drivers ||
        (!p.checked() && !p.cover()) || current.names.in_checker() ||
        (!p.module_level &&
         (timed ? process_edge(timed->timing) != clock
                : !process ||
                    process->procedureKind != ProceduralBlockKind::AlwaysComb)))
        ctx.timing_gap(p.at, "unverified gated assertion site");
      return clock;
    }
  }
  if(timed)
    if(
      const auto reset = async_reset(*timed);
      reset && ctx.design.gated(*reset->edge))
      ctx.timing_gap(p.at, "procedural assertion with gated reset event");
  if(event && ctx.design.gated(*event))
    ctx.timing_gap(p.at, "gated clocking block");
  if(p.timing)
  {
    if(!current.process_clock || !inferred_clock(*p.timing))
      clock = assertion_clock(p.timing->clocking);
    if(
      current.process_clock &&
      !ctx.design.same_clock(clock, current.process_clock))
      ctx.timing_gap(p.at, "conflicting procedural checker clock");
  }
  else if(!clock)
  {
    if(
      const auto *block =
        ctx.compilation.getDefaultClocking(*current.names.scope))
      clock = clocking_block(block->as<ClockingBlockSymbol>());
  }
  return clock;
}

// The clock of a cover or a disable iff must reach every process.
void sva_lowerert::check_property_scope(propertyt &p) const
{
  const auto *event =
    p.timing ? p.timing->clocking.as_if<SignalEventControl>() : nullptr;
  const bool named_clock = event && event->edge == EdgeKind::None;
  // A contract certifies all process edges before lowering. A property on
  // its root uses the ordinary SVA checks including history and cost bounds.
  p.contract_root = ctx.design.clocks && ctx.design.clocks->has_contract() &&
                    current.names.top && p.module_level && p.timing &&
                    !named_clock && !p.disable && !p.fallback;
  p.checker_clock =
    current.names.in_checker() && p.clock && shared_clock(p.clock);
  p.flat = p.contract_root ||
           (p.module_level && p.clock &&
            (current.names.scope == flat_scope || p.checker_clock) &&
            !p.disable && !p.fallback);
  p.shared_cover =
    p.cover() && p.module_level && p.clock &&
    (p.disabled() || !current.names.top || current.names.in_checker()) &&
    shared_clock(p.clock);
  if(p.cover() && !p.gate && !p.flat && !p.shared_cover)
    ctx.gap(p.at, p.description());

  if(
    p.fallback && !p.disable &&
    (current.names.scope->asSymbol().kind == SymbolKind::GenerateBlock ||
     current.names.generate_region))
  {
    auto parent = current.names.scope->asSymbol().getParentScope();
    if(
      current.names.generate_region ||
      (parent && ctx.compilation.getDefaultDisable(*parent) == p.fallback))
      ctx.gap(p.at, "inherited generate disable iff");
  }
  // The clock proof follows direct input bindings through the entire
  // hierarchy. Check the reset's own input origin in disable_condition.
  p.bound_input = !flat_scope && p.module_level &&
                  (p.disable || !current.names.top) && p.timing &&
                  !p.fallback && shared_clock(p.clock);
  if(
    !flat_scope && !ctx.design.process_clocks.empty() &&
    (p.disable || p.fallback) && !p.bound_input && !p.gate)
    ctx.timing_gap(p.at, "disable iff across instance clocks");
}

bool sva_lowerert::two_state_monitor(const propertyt &p) const
{
  if(
    flat_scope || !p.clock || !p.module_level ||
    (p.disable && !p.bound_input) || p.fallback || !p.checked() ||
    !shared_clock(p.clock))
    return false;
  // four_state_fragment already restricted the property to typed
  // predicates and simple implications on this shared clock.
  if(ctx.semantics.four_state)
    return true;
  two_state_monitort check{ctx, current, history_drivers, p.bound_input};
  p.body.visit(check);
  return check.ok;
}

// Admit a temporal property only in a flat design, on a verified shared
// clock, or as an invariant.
void sva_lowerert::check_property_form(propertyt &p) const
{
  // Only the established flat Boolean cover twin uses this special path.
  const auto *neg = p.body.as_if<UnaryAssertionExpr>();
  const auto *strong =
    neg && neg->op == UnaryAssertionOperator::Not && !neg->range
      ? neg->expr.as_if<StrongWeakAssertionExpr>()
      : nullptr;
  if(strong && strong->strength == StrongWeakAssertionExpr::Strong)
  {
    const auto *operand = strong->expr.as_if<SimpleAssertionExpr>();
    if(!p.flat || p.kind != AssertionKind::Assert || !operand)
      ctx.gap(p.at, p.description());
    if(!operand->repetition)
    {
      p.simple = operand;
      p.dual = true;
    }
  }
  if(p.simple && !p.simple->repetition)
    return;
  if(
    p.kind == AssertionKind::CoverProperty &&
    !((p.contract_root || p.shared_cover) &&
      p.body.as_if<SequenceConcatExpr>()))
    ctx.gap(p.at, p.description());
  if(
    p.clock &&
    (flat_scope || p.contract_root || p.checker_clock || p.shared_cover))
    return;
  if(two_state_monitor(p))
    return;
  const auto *u = p.body.as_if<UnaryAssertionExpr>();
  if(
    !p.module_level || !current.names.top || p.disable || p.fallback ||
    !p.checked() || !u || u->op != UnaryAssertionOperator::Always || u->range)
    ctx.gap(p.at, p.description());
  // The generated wrapper can also carry a same-tick implication.
  const auto *design = &ctx.scratch;
  if(!state_predicate(u->expr, design))
  {
    auto *b = u->expr.as_if<BinaryAssertionExpr>();
    if(
      !p.clock || !b ||
      b->op != BinaryAssertionOperator::OverlappedImplication ||
      !state_predicate(b->left, design) || !state_predicate(b->right, design))
      ctx.gap(p.at, "non-Boolean invariant");
  }
  if(
    p.clock ? !shared_clock(p.clock)
            : (!flat_scope || !ctx.design.process_clocks.empty()))
    ctx.timing_gap(p.at, "unverified invariant clock");
}

// Number a use of a named property or sequence, create its locals and
// check its clock.
void sva_lowerert::check_named_use(
  propertyt &p,
  const AssertionInstanceExpression &call,
  bool in_trigger)
{
  const auto at = p.at;
  // Native numbers all named property and sequence uses, including
  // those without locals. Keep declaration symbols out of the RTL.
  const auto number = ++assertions.instance;
  for(const auto *var : call.localVars)
  {
    exprt local{ID_sva_local, types.type(var->getType(), var->location, var)};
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
    (p.dual || (p.kind == AssertionKind::CoverProperty && !p.shared_cover)))
    ctx.gap(at, "named cover or dual");
  const auto *timed = call.body.as_if<ClockingAssertionExpr>();
  if(timed)
  {
    // Slang leaves a defaulted event formal as an inferred-clock call.
    // In a single clock domain it inherits the verified enclosing event.
    const auto *signal =
      inferred_clock(*timed) ? p.clock : assertion_clock(timed->clocking);
    if(!signal)
      ctx.timing_gap(at, "unresolved inferred clock");
    if(p.clock && !ctx.design.same_clock(p.clock, signal))
      ctx.timing_gap(at, "conflicting named assertion clock");
    p.clock = signal;
  }
  if(!call.localVars.empty() && !shared_clock(p.clock))
    ctx.timing_gap(at, "unverified named assertion clock");
  if(
    flat_scope || p.shared_cover || call.body.as_if<SimpleAssertionExpr>() ||
    two_state_monitor(p))
    return;
  const auto *guard =
    (timed ? timed->expr : call.body).as_if<DisableIffAssertionExpr>();
  if(
    !current.names.top || !p.simple || &p.simple->expr != &call || !guard ||
    !call.localVars.empty() || !state_predicate(guard->expr) ||
    !shared_clock(p.clock))
    ctx.timing_gap(at, "unverified named assertion clock");
}

// Count the elaborated call tree before copying any declaration bodies.
// Every event in it must be the clock of the property.
void sva_lowerert::check_property_calls(propertyt &p)
{
  const auto at = p.at;
  std::size_t instances = 0;
  bool in_trigger = false;
  auto check_calls = makeVisitor(
    [&](auto &, const NamedValueExpression &ref)
    {
      if(
        p.gate && !p.module_level &&
        ref.symbol.getParentScope()->asSymbol().kind ==
          SymbolKind::StatementBlock)
        ctx.timing_gap(at, "procedural capture on a gated clock");
    },
    [&](auto &visitor, const ClockingAssertionExpr &event)
    {
      if(p.gate)
        ctx.timing_gap(at, "nested gated property event");
      visitor.visitDefault(event);
    },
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
      if(p.gate)
        ctx.timing_gap(at, "named assertion on a gated clock");
      if(!p.module_level)
        ctx.gap(at, "procedural named assertion");
      if(++instances > 4096)
        ctx.gap(at, "named assertion expansion exceeds 4096 calls");
      check_named_use(p, call, in_trigger);
      visitor.visitDefault(call);
    },
    [&](auto &, const ClockingEventExpression &event)
    {
      if(p.gate)
      {
        if(process_edge(event.timingControl) != p.clock)
          ctx.timing_gap(at, "conflicting gated sampled-value clock");
        return;
      }
      const auto *signal = assertion_clock(event.timingControl);
      if(p.clock && !ctx.design.same_clock(p.clock, signal))
        ctx.timing_gap(
          event.sourceRange.start(), "conflicting sampled-value clock");
      p.clock = signal;
    },
    [&](auto &visitor, const CallExpression &call)
    {
      if(!call.isSystemCall())
      {
        if(p.gate && !ctx.scratch.pure_call(call))
          ctx.timing_gap(at, "impure call on a gated clock");
        return visitor.visitDefault(call);
      }
      const auto name = call.getSubroutineName();
      const auto function = system_function(name);
      if(
        function == system_functiont::signedness_cast ||
        function == system_functiont::bit_vector ||
        function == system_functiont::enum_method)
        return visitor.visitDefault(call);
      if(name == "$inferred_clock")
        return;
      if(name == "$inferred_disable")
        return reject_invalid_default(p.fallback);
      if(name == "$sampled")
        return visitor.visitDefault(call);
      if(name == "triggered")
      {
        if(in_trigger)
          ctx.gap(at, "nested sequence trigger");
        in_trigger = true;
        visitor.visitDefault(call);
        in_trigger = false;
        p.triggers.push_back(&call);
        p.sampled = true;
        return;
      }
      if(p.dual || (p.cover() && !p.gate && !ctx.semantics.four_state))
        ctx.gap(at, "sampled cover or dual");
      p.sampled = true;
      visitor.visitDefault(call);
    });
  p.body.visit(check_calls);
}

// The processes of the same module must share the clock of the property.
void sva_lowerert::check_process_clock(const propertyt &p) const
{
  const auto domain = ctx.design.process_clocks.find(current.names.module);
  if(domain == ctx.design.process_clocks.end())
    return;
  // A flat design whose only extra edges are recognized asynchronous
  // resets: a same-tick check on the clock sees the per-transition model
  // native builds for the same processes.
  std::vector<const Expression *> disables;
  if(p.disable)
    disables.push_back(&p.disable->condition);
  bool reset_exempt = p.module_level && !p.fallback && flat_scope &&
                      current.names.scope == flat_scope && p.clock &&
                      current.reset_domain(ctx.design, p.clock) && !p.sampled &&
                      same_tick(p.body, p.clock, disables);
  // Every disable condition, at the site or in a named body, reads
  // module inputs only and calls nothing.
  for(const auto *condition : disables)
    condition->visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n)
      { reset_exempt &= direct_input(n.symbol); },
      [&](auto &, const HierarchicalValueExpression &)
      { reset_exempt = false; },
      [&](auto &, const ArbitrarySymbolExpression &) { reset_exempt = false; },
      [&](auto &, const CallExpression &) { reset_exempt = false; }));
  if(
    !reset_exempt &&
    (domain->second.mixed ||
     (p.clock && !ctx.design.same_clock(domain->second.signal, p.clock))))
    ctx.timing_gap(p.at, "conflicting sampling event");
}

exprt sva_lowerert::lowered_property(const propertyt &p) const
{
  const bool sequence = p.kind == AssertionKind::CoverSequence;
  const auto *condition =
    !p.disabled() ? nullptr : p.disable ? &p.disable->condition : p.fallback;
  if(condition)
    assertions.samples.reset_mask = reset_disables(*condition);
  auto result =
    p.dual
      ? boolean(exprs.expression(p.simple->expr), ctx.semantics.four_state)
      : assertion_expr(p.body, p.kind, sequence || (p.cover() && p.disabled()));
  assertions.samples.reset_mask.clear();
  if(!condition)
    return result;
  auto reset =
    disable_condition(*condition, p.bound_input, p.module_level && p.clock);
  if(!p.cover())
    return disabled_property(std::move(reset), std::move(result), p.at);
  // A cover requires a complete, enabled match. Sequence disable is
  // normalized to !reset throughout each candidate, including its end.
  result = sva_sequence_disable_iff_exprt{std::move(reset), std::move(result)};
  if(!sequence)
    result = sva_sequence_property_exprt{std::move(result)};
  return result;
}

exprt sva_lowerert::property_condition(
  const ConcurrentAssertionStatement &a,
  bool module_level,
  bool unlabeled,
  bool guarded)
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
  if(inherited)
    reject_invalid_default(fallback);
  const auto &body = disable ? disable->expr : spec;
  if(ctx.semantics.four_state && !four_state_fragment(body))
    ctx.gap(at, "temporal assertion with --four-state");
  propertyt p{
    at,
    a.assertionKind,
    module_level,
    timing,
    disable,
    fallback,
    inherited,
    body};
  p.clock = property_clock(p);
  if(!module_level && timing && !p.gate)
  {
    // An unguarded initial assumption on a primary input samples once,
    // at the first shared edge. Keep it inside EBMC's initial block.
    const auto *process = exprs.procedure.process;
    const auto *input = p.simple && !p.simple->repetition
                          ? p.simple->expr.as_if<NamedValueExpression>()
                          : nullptr;
    if(
      guarded || !process || process->procedureKind != ProceduralBlockKind::Initial ||
      exprs.procedure.delayed_checks || p.kind != AssertionKind::Assume ||
      p.disabled() || !input || !ctx.design.top_inputs.contains(&input->symbol) ||
      !shared_clock(p.clock))
      ctx.timing_gap(at, "procedural clocking event");
  }
  if(
    !p.gate && !ctx.semantics.four_state &&
    a.assertionKind == AssertionKind::CoverProperty && unlabeled &&
    current.names.top && !current.names.in_checker() && !disable && !inherited)
    ctx.gap(at, "unlabeled cover property");
  check_property_scope(p);
  if(!p.gate)
    check_property_form(p);
  const ScopeGuard clear_locals([&] { assertions.samples.locals.clear(); });
  check_property_calls(p);
  if(
    const auto hazard =
      temporal_hazard(body, p.disabled() && !p.gate, p.cover()))
    ctx.gap(at, hazard.reason);
  if(!p.gate)
    check_process_clock(p);

  const auto *clock = p.clock;
  auto &samples = assertions.samples;
  samples.active = clock;
  samples.gate = p.gate ? &*p.gate : nullptr;
  const bool no_mixed = std::none_of(
    ctx.design.process_clocks.begin(),
    ctx.design.process_clocks.end(),
    [](const auto &entry) { return entry.second.mixed; });
  samples.shared =
    p.gate || (clock && (flat_scope || (shared_clock(clock) && no_mixed)));
  const bool monitor = !flat_scope && module_level &&
                       !ctx.design.process_clocks.empty() && samples.shared;
  samples.monitor = monitor && current.names.top;
  samples.child = monitor && !current.names.top;
  samples.frames = history_frames(body);
  const ScopeGuard restore(
    [&]
    {
      samples.active = nullptr;
      samples.gate = nullptr;
      samples.shared = false;
      samples.monitor = false;
      samples.child = false;
      samples.reset_mask.clear();
      samples.frames.clear();
      samples.triggered.clear();
    });
  if(p.gate)
  {
    if(!p.triggers.empty() || (guarded && (!p.simple || p.simple->repetition)))
      ctx.timing_gap(at, "trigger or guarded temporal gated assertion");
    exprt reset = false_exprt{};
    if(p.disabled())
    {
      const auto &d = disable ? disable->condition : *fallback;
      d.visit(
        makeVisitor([&](auto &, const CallExpression &)
                    { ctx.timing_gap(at, "call in gated disable iff"); }));
      reset = disable_condition(d, true);
    }
    auto value = assertion_expr(body, p.kind, false);
    return gated_property(std::move(value), *p.gate, reset, p.cover(), at);
  }
  for(const auto *call : p.triggers)
    samples.triggered.emplace(call, triggered(*call, p.kind));
  auto result = lowered_property(p);
  if(p.dual)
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
  if(ctx.semantics.four_state && p.sampled)
    set_written_source(result, a.propertySpec);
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
  if(
    !reporting_action(pass) ||
    !reporting_action(
      fail,
      kind == AssertionKind::Assert ||
        (kind == AssertionKind::Assume && !ctx.semantics.four_state)))
    ctx.gap(at, "assertion action");
  if(
    site == assertion_sitet::restricted || kind == AssertionKind::Expect ||
    (site == assertion_sitet::loop &&
     (concurrent || ctx.semantics.multi_clock || ctx.semantics.four_state)))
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
        if(!ctx.scratch.pure_call(call))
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
  auto &used = assertions.samples.used_reset_ports;
  used.clear();
  exprt condition;
  const auto local = ctx.recovery.property_scope();
  try
  {
    if(immediate)
    {
      // EBMC gives each iteration of an assert, but only of an assert, its
      // own property.
      if(site == assertion_sitet::loop && kind != AssertionKind::Assert)
        ctx.gap(at, "assumption or cover in a loop");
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
      condition = property_condition(
        *concurrent,
        module_level,
        label.empty(),
        site == assertion_sitet::procedural);
    }
  }
  catch(const lowering_gapt &e)
  {
    // No statement survives recovery. Preserve its kind for target discovery.
    if(concurrent && kind == AssertionKind::Assert && !label.empty())
      symbol.location.set("labeled_concurrent_assert", true);
    ctx.recovery.unsupported_property(symbol, kind, e);
    ctx.add(std::move(symbol));
    return verilog_statementt{ID_skip};
  }
  for(const auto &port : used)
  {
    auto &signal = ctx.symbols.get_writeable_ref(port);
    signal.location.set("reset_masked_port", true);
    // Injection returns only property symbols from its private table.
    if(ctx.scratch.proxy)
      symbol.location.add("reset_masked_ports").get_sub().emplace_back(
        signal.display_name());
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
