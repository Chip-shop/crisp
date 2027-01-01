#include <util/arith_tools.h>

#include <ebmc/ebmc_error.h>
#include <slang/ast/Lookup.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>
#include <slang/util/ScopeGuard.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_bits.h>

#include "slang_sva.h"

namespace slang_to_ebmc
{
// A local initializer can read an earlier local. Native name resolution
// already sees the whole list, whereas slang can still see a shadowed
// outer signal in place of the current or a later declaration.
static SourceLocation shadowed_initializer(
  const syntax::SyntaxList<syntax::LocalVariableDeclarationSyntax> &groups)
{
  std::set<std::string_view> later;
  for(const auto *group : groups)
    for(const auto *d : group->declarators)
      later.insert(d->name.valueText());
  const auto conflict =
    [&](auto &&self, const syntax::SyntaxNode &n) -> SourceLocation
  {
    if(
      (n.kind == syntax::SyntaxKind::IdentifierName ||
       n.kind == syntax::SyntaxKind::IdentifierSelectName) &&
      later.count(n.getFirstToken().valueText()))
      return n.sourceRange().start();
    for(uint32_t i = 0; i < n.getChildCount(); ++i)
      if(auto child = n.childNode(i))
        if(auto at = self(self, *child))
          return at;
    return {};
  };
  for(const auto *group : groups)
    for(const auto *d : group->declarators)
    {
      if(d->initializer)
        if(auto at = conflict(conflict, *d->initializer->expr))
          return at;
      later.erase(d->name.valueText());
    }
  return {};
}

// This check also runs on bound expressions if an unrelated RTL gap
// requests a retry before normal assertion lowering has visited the RHS.
static bool widened_operation(const Expression &source)
{
  bool widened = false;
  source.visit(makeVisitor(
    [&](auto &v, const ConversionExpression &cast)
    {
      if(
        cast.conversionKind == ConversionKind::Propagated &&
        cast.type->isIntegral() && cast.operand().type->isIntegral() &&
        cast.type->getBitWidth() > cast.operand().type->getBitWidth())
        widened = true;
      v.visitDefault(cast);
    }));
  return widened;
}

[[noreturn]] static void
reject(const SourceManager &sources, SourceLocation at, const char *what)
{
  throw ebmc_errort{}.with_exit_code(2).with_location(location(sources, at))
    << "slang frontend: " << what << " not supported";
}

using retry_warningt = std::optional<std::pair<SourceLocation, const char *>>;

// The checks of the parsed hierarchy, which prevent a native retry.
static retry_warningt check_written_assertions(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode)
{
  // A generate limit may leave entire iterations (including child
  // instances) absent from the AST. Follow the parsed instantiations.
  using namespace syntax;
  const auto reject = [&](SourceLocation at, const char *what)
  { slang_to_ebmc::reject(sources, at, what); };
  const auto tops = compilation.getRoot().topInstances;
  std::multimap<std::string_view, const ModuleDeclarationSyntax *> definitions;
  std::vector<const SyntaxNode *> pending;
  for(const auto &tree : compilation.getSyntaxTrees())
    for(const auto *member : tree->root().as<CompilationUnitSyntax>().members)
      if(auto *mod = member->as_if<ModuleDeclarationSyntax>();
         mod && member->kind != SyntaxKind::PackageDeclaration)
        definitions.emplace(mod->header->name.valueText(), mod);
      else
        pending.push_back(member);
  for(const auto *top : tops)
    if(const auto *definition = top->getDefinition().getSyntax())
      pending.push_back(definition);

  // Resolve even bind targets against the complete definition index.
  // Native generation can select a different arm, so include possible
  // children from all arms when auditing a whole-design retry.
  temporal_retryt risk;
  if(mode == assertion_checkt::retry)
  {
    const bool single_clock =
      tops.size() == 1 && audit_clock_domains(compilation).single_clock();
    risk.bind(compilation, sources, single_clock);
  }
  std::set<const SyntaxNode *> seen;
  while(!pending.empty())
  {
    const auto *root = pending.back();
    pending.pop_back();
    if(!seen.insert(root).second)
      continue;
    std::set<std::string_view> references, declarations;
    std::vector<const SyntaxNode *> deferred;
    const auto walk = [&](auto &&self, const SyntaxNode &n) -> void
    {
      // Native RTL has no continuation for procedural cycle waits.
      if(
        n.kind == SyntaxKind::CycleDelay ||
        n.kind == SyntaxKind::RepeatedEventControl)
        reject(n.sourceRange().start(), "procedural cycle wait on retry");
      // A native retry can send a virtual handle to bit-vector
      // flattening as a module instance, which has no bit width.
      if(n.kind == SyntaxKind::VirtualInterfaceType)
        reject(n.sourceRange().start(), "virtual interface");
      if(n.as_if<ConcurrentAssertionStatementSyntax>())
        deferred.push_back(&n);
      else if(auto *why = risk.unsafe(n, declarations))
        reject(n.sourceRange().start(), why);
      const auto declaration = [&](const auto &decl)
      {
        const auto at = decl.name.location();
        if(mode == assertion_checkt::incomplete)
          reject(at, "named assertion in incomplete hierarchy");
        if(decl.portList && !decl.portList->ports.empty())
          reject(at, "named assertion formal ports");
        if(
          root->kind == SyntaxKind::PropertyDeclaration ||
          root->kind == SyntaxKind::SequenceDeclaration ||
          root->kind == SyntaxKind::PackageDeclaration)
          reject(at, "compilation-unit assertion on retry");
        if(auto conflict = shadowed_initializer(decl.variables))
          reject(conflict, "shadowed assertion initializer on retry");
        auto name = decl.name.valueText();
        if(references.count(name) || !declarations.insert(name).second)
          reject(at, "forward or shadowed named assertion on retry");
      };
      if(const auto *prop = n.as_if<PropertyDeclarationSyntax>())
        declaration(*prop);
      if(const auto *seq = n.as_if<SequenceDeclarationSyntax>())
        declaration(*seq);
      // A preceding RTL gap can bypass checking the initializer or
      // action at its use site. Do not retry a potentially widened fill.
      if(n.kind == SyntaxKind::UnbasedUnsizedLiteralExpression)
      {
        bool local_value = false;
        for(auto *p = n.parent.get(); p; p = p->parent.get())
        {
          local_value |= p->kind == SyntaxKind::SequenceMatchList ||
                         p->kind == SyntaxKind::LocalVariableDeclaration;
          if(
            local_value && (p->kind == SyntaxKind::PropertyDeclaration ||
                            p->kind == SyntaxKind::SequenceDeclaration))
            reject(n.sourceRange().start(), "assertion local fill on retry");
        }
      }
      if(const auto *id = n.as_if<IdentifierNameSyntax>())
        references.insert(id->identifier.valueText());
      if(auto *inst = n.as_if<HierarchyInstantiationSyntax>())
      {
        auto [first, last] = definitions.equal_range(inst->type.valueText());
        for(; first != last; ++first)
          pending.push_back(first->second);
      }
      for(uint32_t i = 0; i < n.getChildCount(); ++i)
        if(auto child = n.childNode(i))
          self(self, *child);
    };
    walk(walk, *root);
    for(auto *statement : deferred)
      if(auto *why = risk.unsafe(*statement, declarations))
        reject(statement->sourceRange().start(), why);
  }
  return risk.cost_warning;
}

// The checks of the elaborated uses.
static void check_bound_assertions(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode)
{
  const auto reject = [&](SourceLocation at, const char *what)
  { slang_to_ebmc::reject(sources, at, what); };
  const AssertionInstanceExpression *outer = nullptr;
  auto visitor = makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        v.visitDefault(s);
    },
    [&](auto &v, const AssignmentExpression &assign)
    {
      if(mode == assertion_checkt::retry)
        if(const auto *target = assign.left().getSymbolReference();
           target && target->kind == SymbolKind::LocalAssertionVar)
          if(widened_operation(assign.right()))
            reject(
              assign.right().sourceRange.start(),
              "widened assertion local operation on retry");
      v.visitDefault(assign);
    },
    [&](auto &v, const CallExpression &call)
    {
      // Native projects the argument to two states, and proves that it is
      // known (1800-2017 20.9).
      if(
        mode == assertion_checkt::retry && call.isSystemCall() &&
        call.getSubroutineName() == "$isunknown" &&
        std::ranges::any_of(
          call.arguments(),
          [](const Expression *arg) { return arg->type->isFourState(); }) &&
        !call.getConstant())
        reject(call.sourceRange.start(), "four-state $isunknown on retry");
      v.visitDefault(call);
    },
    [&](auto &v, const AssertionInstanceExpression &instance)
    {
      for(const auto &[formal, actual] : instance.arguments)
        if(formal->isLocalVar())
          reject(formal->location, "local variable assertion formal");
      if(mode == assertion_checkt::retry)
        for(const auto *var : instance.localVars)
          if(const auto *init = var->getInitializer())
            if(widened_operation(*init))
              reject(
                init->sourceRange.start(),
                "widened assertion local operation on retry");
      auto at = instance.sourceRange.start();
      // An untyped argument can expand to a named call. Slang relocates
      // it to the formal use, which may precede the actual's declaration.
      if(outer && instance.syntax)
        for(const auto &[formal, actual] : outer->arguments)
        {
          if(formal->name != instance.syntax->getFirstToken().valueText())
            continue;
          const auto *arg = std::get_if<const Expression *>(&actual);
          const auto *call =
            arg && *arg
              ? (*arg)->template as_if<AssertionInstanceExpression>()
              : nullptr;
          if(call && &call->symbol == &instance.symbol)
            at = call->sourceRange.start();
        }
      if(
        instance.isRecursiveProperty ||
        !sources.isBeforeInCompilationUnit(instance.symbol.location, at)
           .value_or(false))
        reject(at, "recursive or forward named assertion");
      const auto *previous = std::exchange(outer, &instance);
      v.visitDefault(instance);
      outer = previous;
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(visitor);
}

// A native retry can encounter a nil declaration on a forward reference
// or try to assign a bit width to a declaration-only formal. Check the
// selected hierarchy before even an unrelated RTL gap can request a retry.
void check_assertion_bindings(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode,
  messaget &message)
{
  retry_warningt cost_warning;
  if(mode != assertion_checkt::elaborated)
    cost_warning = check_written_assertions(compilation, sources, mode);
  if(mode == assertion_checkt::incomplete)
    return;
  // The syntax walk above still prevents native retries with formals.
  // In an elaborated design slang has already bound each use separately.
  check_bound_assertions(compilation, sources, mode);
  if(cost_warning)
  {
    auto &warning = message.warning();
    warning.source_location = location(sources, cost_warning->first);
    warning << "slang frontend: " << cost_warning->second
            << " on retry; native decides" << messaget::eom;
  }
}

// Check executable effects before any property-local recovery. A call
// nested in a conversion can write RTL even if its result is discarded.
bool has_effect(
  const Expression &expr,
  bool match,
  const declaration_scratcht *design,
  bool allow_samples)
{
  bool effect = false;
  expr.visit(makeVisitor(
    [&](auto &v, const CallExpression &call)
    {
      const bool sample = allow_samples && call.isSystemCall() &&
                          (call.getSubroutineName() == "$inferred_disable" ||
                           system_function(call.getSubroutineName()) ==
                             system_functiont::sampled);
      if(
        call.hasOutputArgs() ||
        (!sample && (design ? !design->pure_call(call) : !call.isSystemCall())))
        effect = true;
      v.visitDefault(call);
    },
    [&](auto &v, const AssignmentExpression &assignment)
    {
      if(!match || &assignment != &expr)
        effect = true;
      v.visitDefault(assignment);
    },
    [&](auto &v, const UnaryExpression &op)
    {
      if(OpInfo::isLValue(op.op) && (!match || &op != &expr))
        effect = true;
      v.visitDefault(op);
    }));
  return effect;
}

void sva_lowerert::index_assertion_locals(
  const InstanceSymbol &top,
  indexed_designt &builder)
{
  const auto actions = [&](std::span<const Expression *const> items)
  {
    for(const auto *item : items)
    {
      const auto *assign = item->as_if<AssignmentExpression>();
      const auto *unary = item->as_if<UnaryExpression>();
      const auto *target = assign  ? assign->left().getSymbolReference()
                           : unary ? unary->operand().getSymbolReference()
                                   : nullptr;
      if(
        !target || target->kind != SymbolKind::LocalAssertionVar ||
        has_effect(*item, true))
        ctx.gap(
          item->sourceRange.start(), "side effect in sequence match action");
    }
  };
  auto visitor = makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &block)
    {
      if(!block.isUninstantiated)
        v.visitDefault(block);
    },
    [&](auto &v, const SequenceWithMatchExpr &group)
    {
      actions(group.matchItems);
      v.visitDefault(group);
    },
    [&](auto &v, const FirstMatchAssertionExpr &first)
    {
      actions(first.matchItems);
      v.visitDefault(first);
    },
    [&](auto &v, const AssertionInstanceExpression &call)
    {
      // Slang binds the local symbols on the instance, not the declaration.
      if(!call.localVars.empty())
        builder.local_examples.emplace(&call.symbol, &call);
      for(const auto *var : call.localVars)
        if(auto *init = var->getInitializer(); init && has_effect(*init, false))
          ctx.gap(var->location, "side effect in assertion local initializer");
      v.visitDefault(call);
    });
  top.visit(visitor);
}

// Preserve the template subset. Equality and assignment have native parser
// IDs. OpInfo::getBinary is only defined for ordinary and compound operators.
static irep_idt declaration_binary_id(syntax::SyntaxKind kind)
{
  using K = syntax::SyntaxKind;
  switch(kind)
  {
  case K::EqualityExpression:
    return ID_verilog_logical_equality;
  case K::InequalityExpression:
    return ID_verilog_logical_inequality;
  case K::CaseEqualityExpression:
    return ID_verilog_case_equality;
  case K::CaseInequalityExpression:
    return ID_verilog_case_inequality;
  case K::WildcardEqualityExpression:
    return ID_verilog_wildcard_equality;
  case K::WildcardInequalityExpression:
    return ID_verilog_wildcard_inequality;
  case K::PowerExpression:
    return ID_power;
  case K::LogicalImplicationExpression:
    return ID_verilog_implies;
  case K::LogicalEquivalenceExpression:
    return ID_verilog_iff;
  case K::AssignmentExpression:
    return ID_verilog_blocking_assign;
  case K::AddAssignmentExpression:
    return ID_verilog_blocking_assign_plus;
  case K::SubtractAssignmentExpression:
    return ID_verilog_blocking_assign_minus;
  case K::NonblockingAssignmentExpression:
    return ID_le;
  case K::LogicalOrExpression:
  case K::LogicalAndExpression:
  case K::LogicalShiftLeftExpression:
  case K::LogicalShiftRightExpression:
  case K::ArithmeticShiftLeftExpression:
  case K::ArithmeticShiftRightExpression:
  case K::MultiplyExpression:
  case K::DivideExpression:
  case K::ModExpression:
  case K::AddExpression:
  case K::SubtractExpression:
  case K::BinaryXorExpression:
  case K::BinaryXnorExpression:
  case K::BinaryOrExpression:
  case K::BinaryAndExpression:
  case K::LessThanExpression:
  case K::GreaterThanExpression:
  case K::GreaterThanEqualExpression:
  case K::LessThanEqualExpression:
    return expr_lowerert::binary_id(OpInfo::getBinary(kind));
  default:
    return ID_nil;
  }
}

exprt sva_lowerert::written_node(
  const syntax::SyntaxNode &n,
  irep_idt id,
  exprt::operandst operands) const
{
  exprt result{id};
  result.operands() = std::move(operands);
  result.add_source_location() = location(ctx.sources, n.sourceRange().start());
  return result;
}

// A repetition [*], [+], [*n], [*m:n], [=n], [=m:n], [->n], or [->m:n] in `n`.
exprt sva_lowerert::written_repetition(
  const syntax::SyntaxNode &n,
  exprt body,
  const syntax::SequenceRepetitionSyntax *rep) const
{
  using namespace syntax;
  using T = parsing::TokenKind;
  if(!rep)
    return body;
  const auto kind = rep->op.kind;
  if(!rep->selector)
  {
    if(kind == T::Star)
      return written_node(
        n,
        ID_sva_sequence_repetition_star,
        {std::move(body), nil_exprt{}, nil_exprt{}});
    if(kind == T::Plus)
      return written_node(
        n,
        ID_sva_sequence_repetition_plus,
        {std::move(body), nil_exprt{}, nil_exprt{}});
    ctx.gap(n.sourceRange().start(), "named repetition");
  }
  const auto id =
    kind == T::Star         ? ID_sva_sequence_repetition_star
    : kind == T::Equals     ? ID_sva_sequence_non_consecutive_repetition
    : kind == T::MinusArrow ? ID_sva_sequence_goto_repetition
                            : ID_nil;
  if(id != ID_nil)
  {
    if(const auto *bit = rep->selector->as_if<BitSelectSyntax>())
      return written_node(
        n, id, {std::move(body), declaration_body(*bit->expr), nil_exprt{}});
    if(const auto *r = rep->selector->as_if<RangeSelectSyntax>())
      return written_node(
        n,
        id,
        {std::move(body),
         declaration_body(*r->left),
         r->right->getFirstToken().kind == T::Dollar
           ? exprt{ID_infinity}
           : declaration_body(*r->right)});
  }
  ctx.gap(n.sourceRange().start(), "named repetition");
}

// An identifier with its selects.
exprt sva_lowerert::written_name(const syntax::SyntaxNode &n) const
{
  using namespace syntax;
  using K = SyntaxKind;
  const auto at = n.sourceRange().start();
  const auto name = std::string(n.getFirstToken().valueText());
  const auto local = current.names.prefix + assertions.scope + name;
  std::optional<exprt> ref;
  if(!assertions.scope.empty() && assertions.pending_locals.count(local))
  {
    ref = exprt{ID_verilog_identifier};
    ref->set(ID_base_name, name);
    ref->set(ID_scope, current.names.lexical_prefix + assertions.scope + name);
    ref->set(ID_preresolved, local);
  }
  else if(n.parent && n.parent->kind == K::ScopedName)
  {
    ref = exprt{ID_verilog_identifier};
    ref->set(ID_base_name, name);
  }
  else
  {
    // Formals and let declarations have no independent RTL symbol.
    const auto *decl = Lookup::unqualified(*assertions.declaration, name);
    if(decl && decl->kind == SymbolKind::AssertionPort)
    {
      ref = exprt{ID_verilog_identifier};
      ref->set(ID_base_name, name);
      ref->set(
        ID_scope, current.names.lexical_prefix + assertions.scope + name);
    }
    else
      ref = types.written_identifier(
        n.as<ExpressionSyntax>(),
        false,
        !decl || decl->kind != SymbolKind::LetDecl);
  }
  if(!ref)
    ctx.gap(at, "unresolved assertion identifier");
  const auto *source = n.as_if<IdentifierSelectNameSyntax>();
  if(source)
    for(auto *sel : source->selectors)
    {
      const auto *bit =
        sel->selector ? sel->selector->as_if<BitSelectSyntax>() : nullptr;
      if(bit)
        ref = written_node(
          n,
          ID_verilog_bit_select,
          {std::move(*ref), declaration_body(*bit->expr)});
      else if(
        auto *range =
          sel->selector ? sel->selector->as_if<RangeSelectSyntax>() : nullptr)
      {
        const auto id = range->kind == K::SimpleRangeSelect
                          ? ID_verilog_non_indexed_part_select
                        : range->kind == K::AscendingRangeSelect
                          ? ID_verilog_indexed_part_select_plus
                          : ID_verilog_indexed_part_select_minus;
        ref = written_node(
          n,
          id,
          {std::move(*ref),
           declaration_body(*range->left),
           declaration_body(*range->right)});
      }
      else
        ctx.gap(at, "assertion range select");
    }
  return std::move(*ref);
}

// The operators of sequences and properties.
std::optional<exprt>
sva_lowerert::sva_operator(const syntax::SyntaxNode &n) const
{
  using namespace syntax;
  using K = SyntaxKind;
  // Slang exposes OpInfo for ordinary expressions. For SVA, translate
  // the parser tokens to the same enums as a bound assertion instance.
  using T = parsing::TokenKind;
  using U = UnaryAssertionOperator;
  const auto unary_id = [](T token, const SelectorSyntax *selector = nullptr)
  {
    static const std::map<T, U> unary{
      {T::NotKeyword, U::Not},
      {T::NextTimeKeyword, U::NextTime},
      {T::SNextTimeKeyword, U::SNextTime},
      {T::AlwaysKeyword, U::Always},
      {T::SAlwaysKeyword, U::SAlways},
      {T::EventuallyKeyword, U::Eventually},
      {T::SEventuallyKeyword, U::SEventually}};
    const auto it = unary.find(token);
    return it == unary.end() ? ID_nil : unary_property_id(it->second, selector);
  };
  if(auto *s = n.as_if<UnaryPropertyExprSyntax>())
  {
    const auto id = unary_id(s->op.kind);
    if(id != ID_nil)
      return written_node(n, id, {declaration_body(*s->expr)});
  }
  if(auto *s = n.as_if<UnarySelectPropertyExprSyntax>(); s && s->selector)
  {
    const auto id = unary_id(s->op.kind, s->selector);
    if(id != ID_nil)
    {
      if(auto *bit = s->selector->as_if<BitSelectSyntax>())
        return written_node(
          n, id, {declaration_body(*bit->expr), declaration_body(*s->expr)});
      if(auto *range = s->selector->as_if<RangeSelectSyntax>();
         range && range->kind == K::SimpleRangeSelect)
        return written_node(
          n,
          id,
          {declaration_body(*range->left),
           declaration_body(*range->right),
           declaration_body(*s->expr)});
    }
  }
  if(auto *s = n.as_if<BinaryPropertyExprSyntax>())
  {
    using B = BinaryAssertionOperator;
    static const std::map<K, B> binary{
      {K::AndPropertyExpr, B::And},
      {K::OrPropertyExpr, B::Or},
      {K::ImpliesPropertyExpr, B::Implies},
      {K::IffPropertyExpr, B::Iff},
      {K::UntilPropertyExpr, B::Until},
      {K::SUntilPropertyExpr, B::SUntil},
      {K::UntilWithPropertyExpr, B::UntilWith},
      {K::SUntilWithPropertyExpr, B::SUntilWith}};
    const auto it = binary.find(n.kind);
    const auto id =
      it != binary.end()                ? binary_property_id(it->second)
      : s->op.kind == T::OrMinusArrow   ? ID_sva_overlapped_implication
      : s->op.kind == T::OrEqualsArrow  ? ID_sva_non_overlapped_implication
      : s->op.kind == T::HashMinusHash  ? ID_sva_overlapped_followed_by
      : s->op.kind == T::HashEqualsHash ? ID_sva_nonoverlapped_followed_by
                                        : ID_nil;
    if(id != ID_nil)
      return written_node(
        n, id, {declaration_body(*s->left), declaration_body(*s->right)});
  }
  if(auto *s = n.as_if<BinarySequenceExprSyntax>())
  {
    const auto id =
      n.kind == K::OrSequenceExpr           ? ID_sva_or
      : n.kind == K::AndSequenceExpr        ? ID_sva_and
      : n.kind == K::IntersectSequenceExpr  ? ID_sva_sequence_intersect
      : n.kind == K::ThroughoutSequenceExpr ? ID_sva_sequence_throughout
      : n.kind == K::WithinSequenceExpr     ? ID_sva_sequence_within
                                            : ID_nil;
    if(id != ID_nil)
      return written_node(
        n, id, {declaration_body(*s->left), declaration_body(*s->right)});
  }
  if(auto *s = n.as_if<StrongWeakPropertyExprSyntax>())
    return written_node(
      n,
      s->keyword.kind == T::StrongKeyword ? ID_sva_strong : ID_sva_weak,
      {declaration_body(*s->expr)});
  if(auto *s = n.as_if<AcceptOnPropertyExprSyntax>())
  {
    const auto id =
      s->keyword.kind == T::AcceptOnKeyword       ? ID_sva_accept_on
      : s->keyword.kind == T::RejectOnKeyword     ? ID_sva_reject_on
      : s->keyword.kind == T::SyncAcceptOnKeyword ? ID_sva_sync_accept_on
      : s->keyword.kind == T::SyncRejectOnKeyword ? ID_sva_sync_reject_on
                                                  : ID_nil;
    if(id != ID_nil)
      return written_node(
        n, id, {declaration_body(*s->condition), declaration_body(*s->expr)});
  }
  return {};
}

// A call of a named sequence, property or let, or of a system function.
exprt sva_lowerert::written_call(
  const syntax::InvocationExpressionSyntax &n) const
{
  using namespace syntax;
  using K = SyntaxKind;
  exprt function{ID_verilog_identifier};
  if(n.left->kind != K::SystemName)
    function = declaration_body(*n.left);
  else
    function.set(ID_base_name, std::string(n.left->getFirstToken().rawText()));
  exprt arguments;
  for(const auto *argument : n.arguments->parameters)
  {
    if(const auto *ordered = argument->as_if<OrderedArgumentSyntax>())
      arguments.add_to_operands(declaration_body(*ordered->expr));
    else if(const auto *named = argument->as_if<NamedArgumentSyntax>())
    {
      auto arg = written_node(
        n,
        ID_verilog_named_port_connection,
        {named->expr ? declaration_body(*named->expr) : nil_exprt{}});
      arg.set(ID_base_name, std::string(named->name.valueText()));
      arguments.add_to_operands(std::move(arg));
    }
    else if(argument->kind == K::EmptyArgument)
      arguments.add_to_operands(nil_exprt{});
    else
      ctx.gap(n.sourceRange().start(), "unsupported assertion argument");
  }
  return written_node(
    n, ID_function_call, {std::move(function), std::move(arguments)});
}

// The declaration stored in the symbol table and module items is an
// unconverted Verilog template, even when no call survives elaboration.
// Slang exposes a typed body on each AssertionInstanceExpression. Reusing
// one here would bake in its conversions, local symbols and evaluated
// bounds. Keep lexical identifiers, literal spelling and written operators
// here. named_call replaces the condition with the bound AST at each use.
exprt sva_lowerert::declaration_body(const syntax::SyntaxNode &n) const
{
  using namespace syntax;
  using K = SyntaxKind;
  const auto at = n.sourceRange().start();
  if(auto *s = n.as_if<SimplePropertyExprSyntax>())
    return declaration_body(*s->expr);
  if(auto *event = n.as_if<SignalEventExpressionSyntax>();
     event && !event->iffClause)
  {
    using T = parsing::TokenKind;
    const auto id =
      event->edge.kind == T::PosEdgeKeyword   ? ID_posedge
      : event->edge.kind == T::NegEdgeKeyword ? ID_negedge
                                              : ID_nil;
    if(id != ID_nil)
      return written_node(n, id, {declaration_body(*event->expr)});
  }
  if(auto *s = n.as_if<SimpleSequenceExprSyntax>())
    return written_repetition(n, declaration_body(*s->expr), s->repetition);
  if(auto *s = n.as_if<ParenthesizedExpressionSyntax>())
    return declaration_body(*s->expression);
  const auto matches = [&](const auto &s, bool first)
  {
    auto body = declaration_body(*s.expr);
    if(!s.matchList && !first)
      return body;
    exprt items;
    if(s.matchList)
      for(const auto *item : s.matchList->items)
        items.add_to_operands(declaration_body(*item));
    else
      items.make_nil();
    return written_node(
      n,
      first ? ID_sva_sequence_first_match : ID_sva_sequence_match_items,
      {std::move(body), std::move(items)});
  };
  if(auto *s = n.as_if<ClockingPropertyExprSyntax>(); s && s->expr)
    return declaration_body(*s->expr);
  if(auto *s = n.as_if<ClockingSequenceExprSyntax>(); s && s->expr)
    return declaration_body(*s->expr);
  if(auto *s = n.as_if<ParenthesizedPropertyExprSyntax>())
    return matches(*s, false);
  if(auto *s = n.as_if<ParenthesizedSequenceExprSyntax>())
    return written_repetition(n, matches(*s, false), s->repetition);
  if(auto *s = n.as_if<FirstMatchSequenceExprSyntax>())
    return matches(*s, true);
  // Declaration records retain the written path. The bound assertion
  // instance below uses slang's actual symbol and checks its clock.
  if(auto *path = n.as_if<ScopedNameSyntax>())
  {
    auto left = declaration_body(*path->left);
    auto right = declaration_body(*path->right);
    return written_node(
      n,
      path->separator.kind == parsing::TokenKind::Dot
        ? ID_hierarchical_identifier
        : ID_verilog_package_scope,
      {std::move(left), std::move(right)});
  }
  if(n.kind == K::IdentifierName || n.kind == K::IdentifierSelectName)
    return written_name(n);
  if(
    n.kind == K::IntegerLiteralExpression ||
    n.kind == K::UnbasedUnsizedLiteralExpression ||
    n.as_if<IntegerVectorExpressionSyntax>())
    return types.written_literal(n.as<ExpressionSyntax>());
  if(auto *s = n.as_if<PrefixUnaryExpressionSyntax>();
     s && s->attributes.empty())
    return written_node(
      n,
      exprs.unary_id(OpInfo::getUnary(n.kind)),
      {declaration_body(*s->operand)});
  if(auto *s = n.as_if<PostfixUnaryExpressionSyntax>();
     s && s->attributes.empty())
    return written_node(
      n,
      exprs.unary_id(OpInfo::getUnary(n.kind)),
      {declaration_body(*s->operand)});
  if(auto *s = n.as_if<MultipleConcatenationExpressionSyntax>())
    return written_node(
      n,
      ID_replication,
      {declaration_body(*s->expression), declaration_body(*s->concatenation)});
  if(auto *s = n.as_if<ConcatenationExpressionSyntax>())
  {
    exprt::operandst parts;
    for(auto *part : s->expressions)
      parts.push_back(declaration_body(*part));
    return written_node(n, ID_concatenation, std::move(parts));
  }
  if(auto *s = n.as_if<ConditionalExpressionSyntax>();
     s && s->attributes.empty() && s->predicate->conditions.size() == 1 &&
     !s->predicate->conditions[0]->matchesClause)
    return written_node(
      n,
      ID_if,
      {declaration_body(*s->predicate->conditions[0]->expr),
       declaration_body(*s->left),
       declaration_body(*s->right)});
  if(auto *s = n.as_if<ElementSelectExpressionSyntax>())
  {
    auto base = declaration_body(*s->left);
    const auto *sel = s->select->selector;
    if(const auto *bit = sel ? sel->as_if<BitSelectSyntax>() : nullptr)
      return written_node(
        n,
        ID_verilog_bit_select,
        {std::move(base), declaration_body(*bit->expr)});
    if(const auto *range = sel ? sel->as_if<RangeSelectSyntax>() : nullptr)
    {
      const auto id = range->kind == K::SimpleRangeSelect
                        ? ID_verilog_non_indexed_part_select
                      : range->kind == K::AscendingRangeSelect
                        ? ID_verilog_indexed_part_select_plus
                        : ID_verilog_indexed_part_select_minus;
      return written_node(
        n,
        id,
        {std::move(base),
         declaration_body(*range->left),
         declaration_body(*range->right)});
    }
    ctx.gap(at, "assertion range select");
  }
  if(auto *s = n.as_if<BinaryExpressionSyntax>(); s && s->attributes.empty())
  {
    const auto id = declaration_binary_id(n.kind);
    if(id != ID_nil)
      return written_node(
        n, id, {declaration_body(*s->left), declaration_body(*s->right)});
  }
  if(auto result = sva_operator(n))
    return std::move(*result);
  if(auto *s = n.as_if<DelayedSequenceExprSyntax>())
  {
    auto lhs = s->first ? declaration_body(*s->first) : exprt{nil_exprt{}};
    for(const auto *part : s->elements)
    {
      if(
        !part->delayVal && !part->range &&
        (part->op.kind == parsing::TokenKind::Star ||
         part->op.kind == parsing::TokenKind::Plus))
      {
        lhs = written_node(
          n,
          part->op.kind == parsing::TokenKind::Star ? ID_sva_cycle_delay_star
                                                    : ID_sva_cycle_delay_plus,
          {std::move(lhs), declaration_body(*part->expr)});
        continue;
      }
      const auto *bounds =
        part->range ? part->range->as_if<RangeSelectSyntax>() : nullptr;
      if(!part->delayVal && !bounds)
        ctx.gap(at, "named sequence delay range");
      lhs = written_node(
        n,
        ID_sva_cycle_delay,
        {std::move(lhs),
         part->delayVal ? declaration_body(*part->delayVal)
                        : declaration_body(*bounds->left),
         part->delayVal ? nil_exprt{}
         : bounds->right->getFirstToken().kind == parsing::TokenKind::Dollar
           ? exprt{ID_infinity}
           : declaration_body(*bounds->right),
         declaration_body(*part->expr)});
    }
    return lhs;
  }
  if(auto *s = n.as_if<InvocationExpressionSyntax>();
     s && s->attributes.empty() && s->arguments &&
     (s->left->kind == K::IdentifierName || s->left->kind == K::ScopedName ||
      (s->left->kind == K::SystemName &&
       (system_function(s->left->getFirstToken().rawText()) ==
          system_functiont::sampled ||
        system_function(s->left->getFirstToken().rawText()) ==
          system_functiont::signedness_cast ||
        system_function(s->left->getFirstToken().rawText()) ==
          system_functiont::bit_vector))))
    return written_call(*s);
  ctx.gap(at, "named assertion body");
}

void sva_lowerert::assertion_declarations(
  const Symbol &symbol,
  const syntax::SyntaxList<syntax::LocalVariableDeclarationSyntax> &variables,
  verilog_sequence_property_declaration_baset &declaration)
{
  if(variables.empty())
    return;
  if(auto at = shadowed_initializer(variables))
    ctx.gap(at, "shadowed assertion local initializer");
  const auto example = ctx.design.local_examples.find(&symbol);
  if(example == ctx.design.local_examples.end())
    ctx.gap(symbol.location, "unused assertion locals");
  const auto locals = example->second->localVars;
  std::size_t index = 0;
  for(const auto *group : variables)
  {
    auto raw = types.declaration_type(group->type);
    if(!raw || !group->attributes.empty())
      ctx.gap(symbol.location, "assertion local type or attributes");
    verilog_declt decl;
    decl.set_class(ID_reg);
    decl.type() = std::move(*raw);
    for(const auto *source : group->declarators)
    {
      if(
        index >= locals.size() ||
        locals[index]->name != source->name.valueText() ||
        !source->dimensions.empty())
        ctx.gap(symbol.location, "assertion local declaration");
      const auto &var = *locals[index++];
      auto t = types.type(var.getType(), var.location, &var);
      if(aggregate(t) || var.getType().isSigned())
        ctx.gap(var.location, "aggregate or signed assertion local");
      auto local = current.named_symbol(
        ctx, assertions.scope + std::string(var.name), t, var.location);
      local.base_name = std::string(var.name);
      local.is_lvalue = true;
      verilog_declaratort d;
      d.id(ID_declarator);
      d.set(ID_base_name, local.base_name);
      d.set(ID_scope, current.names.lexical_prefix + assertions.scope);
      d.type().make_nil();
      if(source->initializer)
        d.value() = declaration_body(*source->initializer->expr);
      decl.declarators().push_back(std::move(d));
      assertions.pending_locals.emplace(local.name, std::move(local));
    }
    declaration.local_declarations().push_back(std::move(decl));
  }
  if(index != locals.size())
    ctx.gap(symbol.location, "assertion local count");
}

void sva_lowerert::named_declaration(const Symbol &symbol)
{
  // Explicit slots expand the bound instance at its use, including its clock.
  if(ctx.semantics.multi_clock)
    return;
  assertions.declaration = &symbol.as<Scope>();
  assertions.scope = std::string(symbol.name) + ".";
  const ScopeGuard restore(
    [&]
    {
      assertions.declaration = nullptr;
      assertions.scope.clear();
      assertions.pending_locals.clear();
    });
  try
  {
    const auto local = ctx.recovery.property_scope();
    const auto *syntax = symbol.getSyntax();
    if(!syntax)
      ctx.gap(symbol.location, "named assertion syntax");
    const bool prop = symbol.kind == SymbolKind::Property;
    verilog_sequence_property_declaration_baset declaration{
      prop ? ID_verilog_property_declaration : ID_verilog_sequence_declaration,
      {},
      nil_exprt{}};
    if(prop)
    {
      const auto &s = syntax->as<syntax::PropertyDeclarationSyntax>();
      assertion_declarations(symbol, s.variables, declaration);
      declaration.type() = verilog_sva_named_property_typet{};
      auto body = declaration_body(*s.propertySpec->expr);
      if(auto *d = s.propertySpec->disable)
      {
        exprt guard{ID_sva_disable_iff};
        guard.add_source_location() =
          location(ctx.sources, d->sourceRange().start());
        guard.add_to_operands(declaration_body(*d->expr), std::move(body));
        body = std::move(guard);
      }
      declaration.cond() = std::move(body);
    }
    else
    {
      const auto &s = syntax->as<syntax::SequenceDeclarationSyntax>();
      assertion_declarations(symbol, s.variables, declaration);
      declaration.type() = verilog_sva_named_sequence_typet{};
      declaration.cond() = declaration_body(*s.seqExpr);
    }
    auto entry = current.named_symbol(
      ctx, std::string(symbol.name), declaration.type(), symbol.location);
    declaration.set(ID_base_name, entry.base_name);
    declaration.add(ID_variables);
    declaration.add_source_location() = entry.location;
    for(auto &local : assertions.pending_locals)
      ctx.add(std::move(local.second));
    ctx.identifiers.emplace(&symbol, entry.name);
    entry.value = declaration;
    ctx.add(std::move(entry));
    current.items.module_items().push_back(std::move(declaration));
  }
  catch(const lowering_gapt &error)
  {
    if(ctx.recovery.strict)
      throw;
    ctx.recovery.invalid_declarations.emplace(&symbol, error);
  }
}

// Native assertion assignments convert the RHS before casting it to the
// local type. Do not rely on context widening of a fill or an operation.
exprt sva_lowerert::assertion_value(
  const Expression &source,
  const typet &target) const
{
  source.visit(makeVisitor(
    [&](auto &, const UnbasedUnsizedIntegerLiteral &literal)
    {
      if(literal.type->getBitWidth() > 1 || verilog_bits(target) > 1)
        ctx.gap(literal.sourceRange.start(), "widened assertion local fill");
    }));
  if(widened_operation(source))
    ctx.gap(source.sourceRange.start(), "widened assertion local operation");
  return exprs.assignment_value(source, target);
}

exprt sva_lowerert::match_items(
  exprt seq,
  std::span<const Expression *const> actions,
  SourceLocation at) const
{
  if(actions.empty())
    return seq;
  exprt items;
  for(const auto *action : actions)
  {
    exprt lhs, rhs;
    if(auto *assign = action->as_if<AssignmentExpression>())
    {
      if(assign->timingControl || assign->isNonBlocking())
        ctx.gap(at, "nonblocking or timed match item");
      lhs = exprs.expression(assign->left(), true);
      const ScopeGuard restore([&] { current.compound_lhs = nullptr; });
      if(assign->op)
        current.compound_lhs = &assign->left();
      rhs = assertion_value(assign->right(), lhs.type());
      exprt update{ID_verilog_blocking_assign};
      update.add_to_operands(exprt{lhs}, std::move(rhs));
      items.add_to_operands(std::move(update));
    }
    else if(auto *u = action->as_if<UnaryExpression>())
    {
      using U = UnaryOperator;
      const bool inc = u->op == U::Preincrement || u->op == U::Postincrement;
      if(!OpInfo::isLValue(u->op))
        ctx.gap(at, "unary match item");
      lhs = exprs.expression(u->operand(), true);
      if(lhs.type().id() != ID_unsignedbv)
        ctx.gap(at, "non-vector local increment");
      const auto width = to_unsignedbv_type(lhs.type()).get_width();
      auto one = from_integer(1, unsignedbv_typet{1});
      rhs = binary_exprt{
        lhs,
        inc ? ID_plus : ID_minus,
        typecast_exprt::conditional_cast(one, unsignedbv_typet{width})};
      items.add_to_operands(
        binary_exprt{lhs, ID_verilog_blocking_assign, std::move(rhs)});
    }
    else
      ctx.gap(at, "unsupported sequence match item");
    if(!is_sva_local_target(lhs))
      ctx.gap(at, "nonlocal match assignment");
  }
  return binary_exprt{
    std::move(seq),
    ID_sva_sequence_match_items,
    std::move(items),
    verilog_sva_sequence_typet{}};
}

exprt sva_lowerert::named_call(
  const AssertionInstanceExpression &call,
  AssertionKind kind,
  bool sequence) const
{
  const auto at = call.sourceRange.start();
  // Sequence and property actuals are themselves bound instances of the
  // formal. They have a body but no independent declaration or RTL symbol.
  const auto *clock = call.body.as_if<ClockingAssertionExpr>();
  const auto &body = clock ? clock->expr : call.body;
  if(call.isRecursiveProperty)
    ctx.gap(at, "recursive named assertion");
  if(
    (clock || !body.as_if<SimpleAssertionExpr>()) && !assertions.samples.active)
    ctx.timing_gap(at, "unverified named assertion clock");
  if(call.symbol.kind == SymbolKind::AssertionPort)
  {
    if(sequence && !call.type->isSequenceType())
      ctx.gap(at, "property in sequence position");
    return assertion_expr(body, kind, sequence);
  }
  if(call.symbol.getParentScope() != current.names.scope)
    ctx.gap(at, "named assertion scope or arguments");
  if(auto bad = ctx.recovery.invalid_declarations.find(&call.symbol);
     bad != ctx.recovery.invalid_declarations.end())
    throw bad->second;
  const auto it = ctx.identifiers.find(&call.symbol);
  if(it == ctx.identifiers.end())
    throw ebmc_errort{}.with_exit_code(2).with_location(
      location(ctx.sources, at))
      << "slang frontend: unresolved named assertion";
  const auto &entry = ctx.symbols.lookup_ref(it->second);
  const bool is_sequence = entry.type.id() == ID_verilog_sva_named_sequence;
  if(
    !is_sequence &&
    (sequence || entry.type.id() != ID_verilog_sva_named_property))
    ctx.gap(at, "property in sequence position");
  sva_sequence_property_instance_exprt instance{
    entry.symbol_expr(),
    {},
    to_verilog_sequence_property_declaration_base(entry.value)};
  instance.type() = is_sequence ? typet{verilog_sva_sequence_typet{}}
                                : typet{verilog_sva_property_typet{}};
  // The declared disable belongs to the instance. Keep it inside the
  // expanded body so it takes precedence over a module default.
  if(auto *d = body.as_if<DisableIffAssertionExpr>())
  {
    auto &mask = assertions.samples.reset_mask;
    const bool outer = !mask.empty();
    const ScopeGuard restore(
      [&]
      {
        if(!outer)
          mask.clear();
      });
    if(!outer)
      mask = reset_disables(d->condition);
    instance.declaration().cond() = disabled_property(
      disable_condition(d->condition),
      assertion_expr(d->expr, kind, false),
      at);
  }
  else
    instance.declaration().cond() = assertion_expr(body, kind, is_sequence);
  exprt initializers{ID_arguments};
  for(const auto *var : call.localVars)
  {
    const auto &local = assertions.samples.locals.at(var);
    const auto *init = var->getInitializer();
    if(init || is_sequence)
      initializers.add_to_operands(binary_exprt{
        local,
        ID_verilog_blocking_assign,
        init ? assertion_value(*init, local.type()) : nil_exprt{}});
  }
  if(!initializers.operands().empty())
  {
    // Sequence locals are private to each match. Property initializers
    // instead bind values for the consequent at the attempt's start.
    auto &cond = instance.declaration().cond();
    const verilog_sva_sequence_typet seq;
    if(is_sequence)
    {
      cond = binary_exprt{
        std::move(cond),
        ID_sva_sequence_match_items,
        std::move(initializers),
        seq};
      cond.set(ID_initial, true);
    }
    else
    {
      auto start = sva_boolean_exprt{true_exprt{}, seq};
      cond = sva_overlapped_implication_exprt{
        binary_exprt{
          std::move(start),
          ID_sva_sequence_match_items,
          std::move(initializers),
          seq},
        std::move(cond)};
    }
  }
  instance.add_source_location() = location(ctx.sources, at);
  if(is_sequence && !sequence)
    return sva_sequence_property_exprt{std::move(instance)};
  return instance;
}
} // namespace slang_to_ebmc
