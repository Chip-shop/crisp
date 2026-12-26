#include <util/arith_tools.h>
#include <util/bitvector_expr.h>

#include <ebmc/ebmc_error.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/ValuePath.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxTree.h>
#include <verilog/aval_bval_encoding.h>

#include "slang_clock.h"
#include "slang_lowering.h"

#include <algorithm>
#include <bit>

namespace slang_to_ebmc
{
void loweringt::index_blocks(design_indext &builder)
{
  // Native syntax IDs count per input file, including its includes.
  // Unselected definitions still contribute IDs before type checking.
  std::map<BufferID, std::size_t> next_id;
  std::set<std::pair<const syntax::SyntaxNode *, std::string_view>> declared;
  const auto id = [&](const syntax::SyntaxNode &node)
  {
    auto loc = ctx.sources.getFullyExpandedLoc(node.sourceRange().start());
    while(const auto parent = ctx.sources.getIncludedFrom(loc.buffer()))
      loc = ctx.sources.getFullyExpandedLoc(parent);
    return std::to_string(next_id[loc.buffer()]++);
  };
  const auto visit = [&](auto &&self, const syntax::SyntaxNode &node) -> void
  {
    using syntax::SyntaxKind;
    if(const auto *element = node.as_if<syntax::DelayedSequenceElementSyntax>())
    {
      if(element->delayVal)
        builder.delays.emplace(
          element->delayVal->sourceRange().start(), element);
      else if(element->range)
        builder.delays.emplace(element->range->sourceRange().start(), element);
    }
    // Parser scopes precede genblk numbering. Anonymous siblings share the
    // enclosing lexical scope, and each declarator is scanned only once,
    // regardless of how many generate iterations contain it.
    if(const auto *d = node.as_if<syntax::DeclaratorSyntax>();
       d && node.parent &&
       (node.parent->kind == SyntaxKind::NetDeclaration ||
        node.parent->kind == SyntaxKind::DataDeclaration))
    {
      const auto *scope = node.parent.get();
      while(scope && !scope->as_if<syntax::ModuleDeclarationSyntax>() &&
            !scope->as_if<syntax::FunctionDeclarationSyntax>() &&
            !scope->as_if<syntax::BlockStatementSyntax>())
      {
        if(const auto *block = scope->as_if<syntax::GenerateBlockSyntax>();
           block && block->beginName)
          break;
        scope = scope->parent.get();
      }
      if(scope && !declared.emplace(scope, d->name.valueText()).second)
        builder.redeclarations.insert(d);
    }
    if(
      node.kind == SyntaxKind::SequentialBlockStatement &&
      !node.as<syntax::BlockStatementSyntax>().blockName)
      builder.block_ids.emplace(&node, id(node));

    if(
      node.kind == SyntaxKind::HierarchicalInstance &&
      !node.as<syntax::HierarchicalInstanceSyntax>().decl)
      builder.block_ids.emplace(&node, "$_&#ANON" + id(node));

    for(std::uint32_t child = 0; child < node.getChildCount(); ++child)
      if(const auto *sub = node.childNode(child))
        self(self, *sub);

    if(node.kind == SyntaxKind::ForLoopStatement)
      builder.block_ids.emplace(&node, id(node));
    else if(node.kind == SyntaxKind::EnumType)
      builder.block_ids.emplace(&node, "enum-" + id(node));
  };
  for(const auto &tree : ctx.compilation.getSyntaxTrees())
    visit(visit, tree->root());
}

verilog_statementt statement_lowerert::assignment(const Expression &e)
{
  const auto at = e.sourceRange.start();
  const auto loc = location(ctx.sources, at);
  if(const auto *unary = e.as_if<UnaryExpression>();
     unary && OpInfo::isLValue(unary->op))
    return verilog_statementt{
      exprs.unary_id(unary->op),
      {exprs.expression(unary->operand(), true)},
      loc};
  const auto *a = e.as_if<AssignmentExpression>();
  if(!a || a->timingControl)
    ctx.gap(at, "procedural assignment");
  if(ctx.semantics.multi_clock && a->isNonBlocking() && procedure.process)
  {
    const auto &p = *procedure.process;
    const auto *timed = p.getBody().as_if<TimedStatement>();
    if(
      p.procedureKind == ProceduralBlockKind::AlwaysComb ||
      (timed && level_sensitive(timed->timing)))
      ctx.gap(at, "nonblocking assignment in combinational process");
  }
  auto lhs = exprs.expression(a->left(), true);
  // Slang already sized the binary operation in a compound step. Its
  // LValueReference reads the old value of the loop variable.
  if(a->op)
  {
    // The target is read and written, so its selectors are evaluated twice.
    const auto *root = &a->left();
    for(;;)
      if(const auto *field = root->as_if<MemberAccessExpression>())
        root = &field->value();
      else if(const auto *element = root->as_if<ElementSelectExpression>())
        root = &element->value();
      else if(const auto *range = root->as_if<RangeSelectExpression>())
        root = &range->value();
      else
        break;
    if(!root->as_if<NamedValueExpression>() || has_effect(a->left(), false))
      ctx.gap(at, "compound assignment target");
    current.compound_lhs = &a->left();
  }
  auto rhs = exprs.assignment_rhs(*a, lhs.type());
  if(procedure.gated_writes)
    procedure.gated_writes->record(*this, *a, lhs, rhs);
  current.compound_lhs = nullptr;
  // Check the RHS before marking a local written. Neither a partial
  // update nor a scheduled write initializes the whole variable here.
  if(!procedure.unwritten_locals.empty() && !a->isNonBlocking() && !a->op)
    if(const auto *target = a->left().as_if<NamedValueExpression>())
      procedure.unwritten_locals.erase(&target->symbol);
  return verilog_statementt{
    a->isNonBlocking() ? ID_verilog_non_blocking_assign
                       : ID_verilog_blocking_assign,
    {std::move(lhs), std::move(rhs)},
    loc};
}

// The command line of a simulation can set the variable to any value, or
// leave it unchanged. An initial block reads it once, before the first cycle.
verilog_statementt statement_lowerert::plusarg(const CallExpression &call)
{
  const auto at = call.sourceRange.start();
  const auto *output = call.arguments().back()->as_if<AssignmentExpression>();
  if(
    !procedure.process || procedure.subroutine || procedure.loop_depth ||
    procedure.process->procedureKind != ProceduralBlockKind::Initial ||
    ctx.recovery.strict || has_effect(*call.arguments().front(), false) ||
    !output || !output->left().type->isIntegral() ||
    has_effect(output->left(), false))
    ctx.gap(at, "$value$plusargs");
  ctx.recovery.omissions.emplace(at, "$value$plusargs gives a free value");
  auto target = exprs.expression(output->left(), true);
  // The RTL builder gives a repeated query the same answer.
  verilog_function_callt query;
  query.function() = verilog_identifier_exprt{"$value$plusargs"};
  query.function().remove(ID_type);
  query.type() = signedbv_typet{32};
  query.arguments() = {
    exprs.expression(*call.arguments().front()), std::move(target)};
  query.add_source_location() = location(ctx.sources, at);
  return static_cast<verilog_statementt &>(static_cast<exprt &>(query));
}

verilog_statementt
statement_lowerert::local_variable(const VariableSymbol &var, bool loop)
{
  ctx.check_attributes(var);
  const auto *init = var.getInitializer();
  if(!loop && var.getType().isString() && (!init || !has_effect(*init, false)))
  {
    // Strings have no storage here. Any use but formatting is a gap.
    ctx.recovery.widen(var.location, "string variable");
    return verilog_statementt{ID_skip};
  }
  // The RTL builder initializes automatic storage on every call (6.21).
  // This supplies the untouched bits of an automatic array when a
  // bounded loop constructs a result one field or lane at a time.
  if(
    !loop && procedure.subroutine &&
    !(var.lifetime == VariableLifetime::Automatic &&
      (ctx.semantics.four_state ||
       (var.getType().isArray() &&
        ctx.design.pure_functions.contains(procedure.subroutine)) ||
       procedure.subroutine->getParentScope()->asSymbol().kind ==
         SymbolKind::Package)))
  {
    // Only automatic declarations are initialized on each call.
    if(init && var.lifetime != VariableLifetime::Automatic)
      ctx.gap(var.location, "initialized subroutine local");
    procedure.unwritten_locals.insert(&var);
  }
  if(loop && !init)
    ctx.gap(var.location, "uninitialized for variable");
  auto symbol = current.named_symbol(
    ctx,
    std::string(var.name),
    types.type(var.getType(), var.location, &var),
    var.location);
  symbol.is_lvalue = true;
  const auto *written = var.getDeclaredType()->getTypeSyntax();
  auto raw = types.declaration_type(written);
  // A bound such as CFG.WIDTH is already resolved on the declarator.
  if(!raw && var.getType().isIntegral())
  {
    if(!ctx.semantics.four_state)
      ctx.recovery.widen(var.location, "resolved local declaration type");
    raw = symbol.type;
  }
  if(!raw)
    ctx.gap(var.location, "local declaration type");
  verilog_statementt result{ID_decl};
  auto &decl = to_verilog_decl(result);
  decl.set_class(loop ? ID_var : ID_reg);
  if(!loop && var.lifetime == VariableLifetime::Automatic)
    decl.add(ID_verilog_lifetime).id(ID_automatic);
  else if(!loop && procedure.subroutine)
    if(const auto lifetime = local_lifetime(var); !lifetime.empty())
      decl.add(ID_verilog_lifetime).id(lifetime);
  decl.type() = std::move(*raw);
  verilog_declaratort d;
  d.id(ID_declarator);
  d.set(ID_base_name, symbol.base_name);
  d.set(ID_scope, current.names.lexical_prefix);
  d.identifier(symbol.name);
  d.type() = symbol.type;
  d.add_source_location() = symbol.location;
  ctx.identifiers.emplace(&var, symbol.name);
  ctx.add(std::move(symbol));
  if(init)
  {
    d.value() = exprs.assignment_value(*init, d.type());
    procedure.unwritten_locals.erase(&var);
  }
  decl.declarators().push_back(std::move(d));
  result.add_source_location() = location(ctx.sources, var.location);
  return result;
}

static constexpr unsigned loop_limit = 4096;

verilog_statementt statement_lowerert::loop_body(const Statement &body)
{
  const auto entry = procedure.unwritten_locals;
  ++procedure.loop_depth;
  auto result = statement(body);
  --procedure.loop_depth;
  procedure.unwritten_locals = entry;
  return result;
}

verilog_statementt statement_lowerert::counted_loop(const Statement &s)
{
  const auto at = s.sourceRange.start();
  ctx.recovery.widen(at, "statement " + std::string(toString(s.kind)));
  const auto *repeat = s.as_if<RepeatLoopStatement>();
  const auto *each = s.as_if<ForeachLoopStatement>();
  verilog_fort result;
  const signedbv_typet integer{32};
  auto counter = current.named_symbol(
    ctx, "$loop$" + std::to_string(ctx.symbols.symbols.size()), integer, at);
  counter.is_lvalue = true;
  const auto index = counter.symbol_expr();
  ctx.add(std::move(counter));

  uint64_t count = 1;
  if(repeat)
  {
    const auto n = exprs.integer_constant(repeat->count);
    if(!n || *n < 0 || *n > loop_limit || has_effect(repeat->count, false))
      ctx.gap(at, "repeat count outside constant range 0..4096");
    count = *n;
  }
  else
  {
    // Use one loop frame even for multiple dimensions: break exits the
    // entire foreach. The rightmost non-skipped index changes fastest.
    if(has_effect(each->arrayRef, false))
      ctx.gap(at, "effectful foreach array");
    for(auto it = each->loopDims.rbegin(); it != each->loopDims.rend(); ++it)
    {
      if(!it->range)
        ctx.gap(at, "dynamic foreach dimension");
      if(!it->loopVar)
        continue;
      const auto width = it->range->fullWidth();
      if(width > loop_limit / count)
        ctx.gap(at, "foreach exceeding 4096 iterations");
      auto offset = mod_exprt{
        div_exprt{index, from_integer(count, integer)},
        from_integer(width, integer)};
      procedure.iterators.emplace(
        it->loopVar,
        node(
          it->range->isDescending() ? ID_minus : ID_plus,
          integer,
          {from_integer(it->range->left, integer), std::move(offset)}));
      count *= width;
    }
  }

  verilog_declaratort d;
  d.id(ID_declarator);
  d.identifier(index.identifier());
  d.type() = integer;
  d.value() = from_integer(0, integer);
  auto &init = result.initialization().emplace_back(ID_decl);
  auto &decl = to_verilog_decl(init);
  decl.set_class(ID_var);
  decl.type() = integer;
  decl.declarators().push_back(std::move(d));
  result.condition() =
    binary_relation_exprt{index, ID_lt, from_integer(count, integer)};
  result.inc_statement() = verilog_statementt{ID_preincrement, {index}};
  result.body() = loop_body(repeat ? repeat->body : each->body);
  if(each)
    for(const auto &dim : each->loopDims)
      procedure.iterators.erase(dim.loopVar);
  result.add_source_location() = location(ctx.sources, at);
  return result;
}

verilog_statementt statement_lowerert::while_loop(
  const Statement &s,
  const Expression &cond,
  const Statement &body)
{
  const auto at = s.sourceRange.start();
  if(!ctx.semantics.four_state)
    ctx.recovery.widen(at, "statement " + std::string(toString(s.kind)));
  if(has_effect(cond, false))
    ctx.gap(at, "effectful while condition");
  verilog_fort result;
  result.set(ID_C_bound, loop_limit);
  result.set(ID_dowhile, s.kind == StatementKind::DoWhileLoop);
  result.condition() =
    boolean(exprs.expression(cond), ctx.semantics.four_state);
  result.condition().add_source_location() =
    location(ctx.sources, cond.sourceRange.start());
  result.inc_statement().id(ID_skip);
  result.body() = loop_body(body);
  result.add_source_location() = location(ctx.sources, at);
  return result;
}

std::pair<const ValueSymbol *, const Expression *>
loop_initializer(const ForLoopStatement &loop)
{
  if(loop.loopVars.size() == 1)
  {
    const auto *var = loop.loopVars.front();
    return {var, var->getInitializer()};
  }
  if(loop.initializers.size() == 1)
  {
    const auto *a = loop.initializers.front()->as_if<AssignmentExpression>();
    const auto *lhs = a ? a->left().as_if<NamedValueExpression>() : nullptr;
    if(lhs && a->isBlocking() && !a->op)
      return {&lhs->symbol, &a->right()};
  }
  return {};
}

// Slang's flow analysis cannot unroll a loop with a static index. Check
// whether its first iteration is guaranteed before reasoning about writes.
static bool enter_loop(const ForLoopStatement &loop, EvalContext &eval)
{
  const auto [var, init] = loop_initializer(loop);
  if(
    !init || !loop.stopExpr || has_effect(*init, false) ||
    has_effect(*loop.stopExpr, false))
    return false;
  eval.pushEmptyFrame();
  auto start = init->eval(eval);
  if(!start)
    return false;
  eval.createLocal(var, std::move(start));
  return loop.stopExpr->eval(eval).isTrue() && eval.getAllDiagnostics().empty();
}

// Prove coverage for a single unconditional store by evaluating only control
// and selectors. ValuePath supplies offsets for packed and unpacked objects.
static const ValueSymbol *filled_target(
  const ForLoopStatement &loop,
  EvalContext &eval,
  const design_indext &design)
{
  const Statement *stmt = &loop.body;
  while(const auto *block = stmt->as_if<BlockStatement>())
    stmt = &block->body;
  const auto *body = stmt->as_if<ExpressionStatement>();
  const auto *store = body ? body->expr.as_if<AssignmentExpression>() : nullptr;
  if(
    !store || !store->isBlocking() || store->op || loop.steps.size() != 1 ||
    has_effect(*loop.steps.front(), true) || has_effect(*store, true, &design))
    return nullptr;
  const auto *target = store->left().getSymbolReference();
  if(
    !target || target == loop_initializer(loop).first ||
    target->kind != SymbolKind::Variable)
    return nullptr;
  std::set<std::pair<uint64_t, uint64_t>> ranges;
  for(unsigned i = 0; i <= loop_limit; ++i)
  {
    const auto test = loop.stopExpr->eval(eval);
    if(test.isFalse() && eval.getAllDiagnostics().empty())
    {
      uint64_t end = 0;
      for(const auto &[lo, hi] : ranges)
      {
        if(lo > end)
          return nullptr;
        end = std::max(end, hi + 1);
      }
      const auto &symbol = target->as<ValueSymbol>();
      return end == symbol.getType().getSelectableWidth() ? &symbol : nullptr;
    }
    if(!test.isTrue())
      break;
    ValuePath lane(store->left(), eval);
    if(!lane.isFullyStatic() || !loop.steps.front()->eval(eval))
      break;
    ranges.insert(lane.lspBounds);
  }
  return nullptr;
}

verilog_statementt statement_lowerert::for_loop(const ForLoopStatement &loop)
{
  const auto at = loop.sourceRange.start();
  const auto id = ctx.design.block_ids.find(loop.syntax);
  if(
    id == ctx.design.block_ids.end() || !loop.stopExpr || loop.steps.empty() ||
    (loop.loopVars.empty() && loop.initializers.empty()))
    ctx.gap(at, "for loop header");
  verilog_fort result;
  result.set(ID_block_id, id->second);
  result.set(ID_C_bound, loop_limit);
  const auto length = current.names.prefix.size();
  if(!loop.loopVars.empty())
    current.names.prefix += id2string(id->second) + ".";
  for(const auto *var : loop.loopVars)
    result.initialization().push_back(local_variable(*var, true));
  for(const auto *init : loop.initializers)
    result.initialization().push_back(assignment(*init));
  result.condition() =
    boolean(exprs.expression(*loop.stopExpr), ctx.semantics.four_state);
  // There may be zero iterations. The step cannot define a local on
  // entry to the first iteration either.
  const auto entry = procedure.unwritten_locals;
  if(loop.steps.size() == 1)
    result.inc_statement() = assignment(*loop.steps.front());
  else
  {
    // Execute comma-separated steps in order, including on continue.
    result.inc_statement().id(ID_block);
    for(const auto *step : loop.steps)
      result.inc_statement().add_to_operands(assignment(*step));
  }
  procedure.unwritten_locals = entry;
  result.body() = loop_body(loop.body);
  if(procedure.subroutine && !entry.empty())
  {
    EvalContext eval(*procedure.subroutine);
    if(enter_loop(loop, eval))
      if(const auto *target = filled_target(loop, eval, ctx.design))
        procedure.unwritten_locals.erase(target);
  }
  result.add_source_location() = location(ctx.sources, at);
  current.names.prefix.resize(length);
  return result;
}

// A trailing else can bind to the last unbraced assertion in a chain of
// if statements. The native parser and slang need not choose the same owner.
static bool open_assertion(const Statement &s)
{
  if(const auto *block = s.as_if<BlockStatement>())
    return (!block->syntax ||
            !block->syntax->as_if<syntax::BlockStatementSyntax>()) &&
           open_assertion(block->body);
  if(const auto *cond = s.as_if<ConditionalStatement>())
    return open_assertion(cond->ifFalse ? *cond->ifFalse : cond->ifTrue);
  if(const auto *loop = s.as_if<ForLoopStatement>())
    return open_assertion(loop->body);
  if(const auto *loop = s.as_if<RepeatLoopStatement>())
    return open_assertion(loop->body);
  if(const auto *loop = s.as_if<ForeachLoopStatement>())
    return open_assertion(loop->body);
  if(const auto *loop = s.as_if<WhileLoopStatement>())
    return open_assertion(loop->body);
  return s.as_if<ImmediateAssertionStatement>() ||
         s.as_if<ConcurrentAssertionStatement>();
}

// A block that Slang adds around a statement without a written begin/end
verilog_statementt statement_lowerert::synthetic_block(
  const BlockStatement &b,
  bool interface_scope)
{
  const auto at = b.sourceRange.start();
  // A label on a check creates a synthetic block in slang. A real
  // begin/end enclosing just one check still introduces a scope.
  if(
    b.blockSymbol && (b.body.as_if<ImmediateAssertionStatement>() ||
                      b.body.as_if<ConcurrentAssertionStatement>()))
    return sva.assertion(
      b.body,
      std::string(b.blockSymbol->name),
      procedure.assertion_site(interface_scope));
  // Slang binds a for declaration as a synthetic block containing
  // variable initializers followed by the loop. Native owns them in op0.
  if(b.syntax && b.syntax->kind == syntax::SyntaxKind::ForLoopStatement)
  {
    if(const auto *list = b.body.as_if<StatementList>();
       list && !list->list.empty())
    {
      const auto *loop = list->list.back()->as_if<ForLoopStatement>();
      if(loop && list->list.size() == loop->loopVars.size() + 1)
      {
        for(std::size_t i = 0; i < loop->loopVars.size(); ++i)
        {
          const auto *decl = list->list[i]->as_if<VariableDeclStatement>();
          if(!decl || &decl->symbol != loop->loopVars[i])
            ctx.gap(at, "for initialization");
        }
        return for_loop(*loop);
      }
    }
  }
  if(
    b.syntax && b.syntax->kind == syntax::SyntaxKind::ForeachLoopStatement &&
    b.blockSymbol && b.blockSymbol->name.empty() &&
    b.body.as_if<ForeachLoopStatement>())
    return counted_loop(b.body);
  if(b.blockSymbol)
  {
    // Slang wraps a labeled if in a synthetic block. Native keeps
    // the label but introduces no scope for the enclosed checks.
    const auto *label =
      b.syntax ? b.syntax->as_if<syntax::StatementSyntax>() : nullptr;
    if(
      !label || !label->label || b.blockSymbol->name.empty() ||
      !b.body.as_if<ConditionalStatement>())
      ctx.gap(at, "implicit named block");
    for(const auto &member : b.blockSymbol->members())
      if(member.kind != SymbolKind::StatementBlock)
        ctx.gap(at, "implicit named block");
    verilog_label_statementt wrapper;
    wrapper.set(ID_base_name, std::string(b.blockSymbol->name));
    wrapper.statement() = statement(b.body);
    wrapper.add_source_location() = location(ctx.sources, at);
    return wrapper;
  }
  return statement(b.body, interface_scope);
}

verilog_statementt statement_lowerert::sequential_block(
  const BlockStatement &b,
  bool interface_scope)
{
  const auto at = b.sourceRange.start();
  if(b.blockKind != StatementBlockKind::Sequential)
    ctx.gap(at, "parallel block");
  const auto *syntax =
    b.syntax ? b.syntax->as_if<syntax::BlockStatementSyntax>() : nullptr;
  if(!syntax)
    return synthetic_block(b, interface_scope);
  verilog_statementt result{ID_block};
  if(syntax->blockName)
  {
    result.set(ID_base_name, std::string(syntax->blockName->name.valueText()));
    // Native interface_statement visits event guards and sequential
    // blocks. An if, case or loop still scopes names but stops this walk.
    if(interface_scope)
      ctx.add(current.named_symbol(
        ctx, result.get(ID_base_name), typet{ID_named_block}, at));
  }
  else if(const auto id = ctx.design.block_ids.find(syntax);
          id != ctx.design.block_ids.end())
    result.set(ID_block_id, id->second);
  else
    ctx.gap(at, "unindexed sequential block");

  auto &names = current.names;
  const auto prefix = names.prefix.size();
  const auto lexical = names.lexical_prefix.size();
  auto name = result.get(syntax->blockName ? ID_base_name : ID_block_id);
  names.prefix += id2string(name) + ".";
  names.lexical_prefix += id2string(name) + ".";
  // Slang binds both "begin : name" and "name: begin" to block symbols.
  const bool named = b.blockSymbol && !b.blockSymbol->name.empty();
  if(named)
    procedure.named_blocks[b.blockSymbol].name = names.prefix;
  if(const auto *list = b.body.as_if<StatementList>())
  {
    for(const auto *stmt : list->list)
      result.operands().push_back(statement(*stmt, interface_scope));
  }
  else if(!syntax->items.empty())
    result.operands().push_back(statement(b.body, interface_scope));

  names.prefix.resize(prefix);
  names.lexical_prefix.resize(lexical);
  result.add_source_location() = location(ctx.sources, at);
  if(named)
  {
    auto block = procedure.named_blocks.extract(b.blockSymbol);
    if(block.mapped().disabled)
    {
      // A targeted block is a single pass with its own exit. Ordinary
      // break and continue still target the enclosing source loop.
      procedure.unwritten_locals.merge(block.mapped().unwritten);
      verilog_fort wrapper;
      wrapper.set(ID_named_block, block.mapped().name);
      wrapper.set(ID_dowhile, true);
      wrapper.condition() = false_exprt{};
      wrapper.inc_statement().id(ID_skip);
      wrapper.body() = std::move(result);
      wrapper.add_source_location() = location(ctx.sources, at);
      return wrapper;
    }
  }
  return result;
}

// An if or case statement, with the assertions of its unique, unique0 or
// priority qualifier.
struct statement_lowerert::branchingt
{
  statement_lowerert &rtl;
  const Statement &s;

  lowering_contextt &ctx = rtl.ctx;
  procedure_statet &procedure = rtl.procedure;
  const expr_lowerert &exprs = rtl.exprs;
  const SourceLocation at = s.sourceRange.start();
  verilog_statementt result{};
  // Capture each nontrivial predicate once for both the assertion and
  // the first-match statement. A default arm satisfies coverage only.
  verilog_statementt prefix{ID_block};

  using Q = UniquePriorityCheck;
  bool checking(Q check) const
  {
    return check != Q::None && ctx.design.check_qualifiers;
  }
  verilog_declt capture(exprt &value, SourceLocation where);
  void capture_once(exprt &value);
  verilog_statementt matched_body(const Statement &arm, std::size_t start);
  bool predicates(exprt::operandst &matches);
  void qualifier(Q check, const char *kind);
  exprt case_label(
    const CaseStatement &,
    const Expression &label,
    const exprt &selector,
    bool predicate,
    bool &vector_label) const;
  verilog_statementt finish();
  verilog_statementt lower(const ConditionalStatement &);
  verilog_statementt lower(const PatternCaseStatement &);
  verilog_statementt lower(const CaseStatement &);
};

// Evaluate once on each entry, before RTL substitutes the uses.
verilog_declt
statement_lowerert::branchingt::capture(exprt &value, SourceLocation where)
{
  auto temp = rtl.current.named_symbol(
    ctx,
    "$match" + std::to_string(ctx.symbols.symbols.size()),
    value.type(),
    where);
  temp.is_lvalue = true;
  verilog_declt decl;
  decl.set_class(ID_reg);
  decl.add(ID_verilog_lifetime).id(ID_automatic);
  verilog_declaratort d;
  d.id(ID_declarator);
  d.identifier(temp.name);
  d.set(ID_base_name, temp.base_name);
  d.type() = temp.type;
  d.value() = std::move(value);
  decl.declarators().push_back(std::move(d));
  value = temp.symbol_expr();
  ctx.add(std::move(temp));
  return decl;
}

void statement_lowerert::branchingt::capture_once(exprt &value)
{
  if(value.id() != ID_symbol && !value.is_constant())
    prefix.operands().push_back(capture(value, at));
}

// A pattern variable captures the value at the match. Materialize it
// before any blocking assignment in the arm can change the selector.
verilog_statementt statement_lowerert::branchingt::matched_body(
  const Statement &arm,
  std::size_t start)
{
  if(!arm.as_if<BlockStatement>() || !arm.as<BlockStatement>().blockSymbol)
    return rtl.statement(arm);
  const auto &block = arm.as<BlockStatement>();
  const auto *syntax = block.blockSymbol->getSyntax();
  const auto &body =
    syntax && syntax->kind == syntax::SyntaxKind::SequentialBlockStatement
      ? arm
      : block.body;
  verilog_statementt result{ID_block};
  for(auto i = start; i < exprs.bindings.size(); ++i)
  {
    auto &[var, value] = exprs.bindings[i];
    result.operands().push_back(capture(value, var->location));
  }
  result.operands().push_back(rtl.statement(body));
  return result;
}

// Collect the predicate of each branch. Return whether a final else or a
// default covers the other values.
bool statement_lowerert::branchingt::predicates(exprt::operandst &matches)
{
  bool fallback = false;
  if(result.id() == ID_if)
  {
    exprt *arm = &result;
    const auto *source = &s.as<ConditionalStatement>();
    for(;;)
    {
      for(const auto &test : source->conditions)
        if(has_effect(*test.expr, false, &ctx.design))
          ctx.gap(at, "effectful qualified if condition");
      auto &test = arm->operands().front();
      capture_once(test);
      matches.push_back(test);
      if(arm->operands().size() != 3)
        break;
      arm = &arm->operands().back();
      source = source->ifFalse->as_if<ConditionalStatement>();
      if(!source || arm->id() != ID_if)
      {
        fallback = true;
        break;
      }
    }
  }
  else
  {
    auto &items = result.operands();
    auto &selector = items.front();
    capture_once(selector);
    for(size_t i = 1; i < items.size(); ++i)
    {
      auto &labels = items[i].operands().front();
      if(labels.id() == ID_default)
      {
        fallback = true;
        continue;
      }
      // Comma-separated labels are one branch. Wildcard and pattern
      // cases have already been reduced to predicates against true.
      exprt::operandst tests;
      for(auto &label : labels.operands())
      {
        capture_once(label);
        tests.push_back(equal_exprt{
          typecast_exprt::conditional_cast(selector, label.type()), label});
      }
      matches.push_back(disjunction(tests));
    }
  }
  return fallback;
}

void statement_lowerert::branchingt::qualifier(Q check, const char *kind)
{
  if(check == Q::None)
    return;
  const std::string name = check == Q::Unique    ? "unique"
                           : check == Q::Unique0 ? "unique0"
                                                 : "priority";
  if(!checking(check))
  {
    ctx.recovery.omissions.emplace(
      at, name + " " + kind + " violation checks omitted");
    return;
  }
  if(
    procedure.subroutine &&
    !ctx.design.pure_functions.contains(procedure.subroutine))
    ctx.gap(at, "qualifier assertion in an impure subroutine");

  exprt::operandst matches;
  const bool fallback = predicates(matches);
  const auto label = name + (result.id() == ID_if ? "_if_" : "_case_");
  if(check != Q::Priority && matches.size() > 1)
    prefix.operands().push_back(rtl.sva.diagnostic_assertion(
      at,
      label + "no_overlap",
      onehot0_exprt{
        concatenation_exprt{matches, unsignedbv_typet{matches.size()}}}));
  if(check != Q::Unique0 && !fallback)
    prefix.operands().push_back(
      rtl.sva.diagnostic_assertion(at, label + "match", disjunction(matches)));
}

verilog_statementt statement_lowerert::branchingt::finish()
{
  if(!prefix.operands().empty())
  {
    result.add_source_location() = location(ctx.sources, at);
    prefix.operands().push_back(std::move(result));
    result = std::move(prefix);
  }
  result.add_source_location() = location(ctx.sources, at);
  return result;
}

verilog_statementt
statement_lowerert::branchingt::lower(const ConditionalStatement &cond)
{
  if(auto it = ctx.design.live_calls.find(procedure.subroutine);
     it != ctx.design.live_calls.end() && it->second == &cond)
    return verilog_statementt{ID_skip};
  if(
    cond.check != UniquePriorityCheck::None && !ctx.semantics.four_state &&
    !ctx.semantics.multi_clock)
    ctx.recovery.widen(at, "qualified if statement");
  const bool matching = std::any_of(
    cond.conditions.begin(),
    cond.conditions.end(),
    [](const auto &c) { return c.pattern != nullptr; });
  if(!matching && cond.conditions.size() != 1)
    ctx.gap(at, "multiple conditions without pattern");
  const auto start = exprs.bindings.size();
  auto restore = ScopeGuard([&] { exprs.bindings.resize(start); });
  if(cond.ifFalse && open_assertion(cond.ifTrue))
    ctx.gap(at, "ambiguous assertion else");
  const auto &test = *cond.conditions.front().expr;
  const auto constant = matching || ctx.semantics.four_state
                          ? std::nullopt
                          : exprs.integer_constant(test);
  if(
    constant == 0 && !cond.ifFalse && procedure.process &&
    procedure.process->procedureKind == ProceduralBlockKind::Initial &&
    !has_effect(test, false) && !ctx.design.check_qualifiers)
  {
    qualifier(cond.check, "if");
    return verilog_statementt{ID_skip};
  }
  const auto branch = [&](const Statement &body, bool selected)
  {
    const bool saved = procedure.unevaluated_branch;
    procedure.unevaluated_branch |= !selected;
    auto result = rtl.statement(body);
    procedure.unevaluated_branch = saved;
    return result;
  };

  const auto entry = procedure.unwritten_locals;
  result.id(ID_if);
  result.operands() = {
    matching ? exprs.matches(cond.conditions)
             : boolean(exprs.expression(test), ctx.semantics.four_state),
    matching ? matched_body(cond.ifTrue, start)
             : branch(cond.ifTrue, !constant || *constant != 0)};
  auto then_unwritten = std::move(procedure.unwritten_locals);
  procedure.unwritten_locals = entry;
  if(cond.ifFalse)
    result.operands().push_back(
      branch(*cond.ifFalse, !constant || *constant == 0));
  procedure.unwritten_locals.merge(then_unwritten);
  qualifier(cond.check, "if");
  return finish();
}

verilog_statementt
statement_lowerert::branchingt::lower(const PatternCaseStatement &cases)
{
  if(
    cases.condition != CaseStatementCondition::Normal ||
    has_effect(cases.expr, false))
    ctx.gap(at, "wildcard or effectful pattern case");
  auto value = exprs.expression(cases.expr);
  if(checking(cases.check))
    capture_once(value);
  result.id(ID_verilog_case);
  result.operands().push_back(true_exprt{});
  const auto entry = procedure.unwritten_locals;
  auto unwritten = cases.defaultCase ? decltype(entry){} : entry;
  for(const auto &group : cases.items)
  {
    const auto start = exprs.bindings.size();
    auto restore = ScopeGuard([&] { exprs.bindings.resize(start); });
    auto test = exprs.match(*group.pattern, value);
    if(group.filter)
    {
      if(has_effect(*group.filter, false))
        ctx.gap(at, "effectful pattern filter");
      test = and_exprt{test, boolean(exprs.expression(*group.filter))};
    }
    exprt labels;
    labels.operands().push_back(std::move(test));
    exprt item{ID_case_item};
    item.operands() = {std::move(labels), matched_body(*group.stmt, start)};
    result.operands().push_back(std::move(item));
    unwritten.merge(procedure.unwritten_locals);
    procedure.unwritten_locals = entry;
  }
  if(cases.defaultCase)
  {
    exprt item{ID_case_item};
    item.operands() = {exprt{ID_default}, rtl.statement(*cases.defaultCase)};
    result.operands().push_back(std::move(item));
    unwritten.merge(procedure.unwritten_locals);
  }
  procedure.unwritten_locals = std::move(unwritten);
  qualifier(cases.check, "case matches");
  return finish();
}

exprt statement_lowerert::branchingt::case_label(
  const CaseStatement &cases,
  const Expression &label,
  const exprt &selector,
  bool predicate,
  bool &vector_label) const
{
  // RTL substitutes all labels in reverse order, even after a match.
  // Retrying through native would execute the same unsafe calls.
  if(has_effect(label, false))
    throw ebmc_errort{}.with_exit_code(2).with_location(
      location(ctx.sources, label.sourceRange.start()))
      << "slang frontend: effectful case label not supported";
  if(predicate)
  {
    const auto *source = &label;
    auto match =
      exprs.membership(cases.expr, {&source, 1}, cases.condition, &selector);
    if(ctx.semantics.four_state)
      match = boolean(std::move(match), true);
    return match;
  }
  auto value = exprs.expression(label);
  if(is_four_valued(value))
    ctx.gap(label.sourceRange.start(), "four-state case label");
  if(const auto kind = exprs.aggregate_kind(label, value))
    ctx.gap(label.sourceRange.start(), id2string(*kind) + " case label");
  // A one-bit vector label can cause slang to cast the label to
  // the scalar selector. Native instead widens the selector.
  if(
    result.operands().front().type().id() == ID_bool &&
    value.id() == ID_typecast && value.type().id() == ID_bool &&
    value.operands().front().type() == unsignedbv_typet{1})
  {
    value = exprt{value.operands().front()};
    vector_label = true;
  }
  return value;
}

verilog_statementt
statement_lowerert::branchingt::lower(const CaseStatement &cases)
{
  if(
    cases.check != UniquePriorityCheck::None && !ctx.semantics.four_state &&
    !ctx.semantics.multi_clock)
    ctx.recovery.widen(at, "qualified case statement");
  const bool predicate_labels =
    ctx.semantics.four_state ||
    cases.condition != CaseStatementCondition::Normal;
  if(predicate_labels && !ctx.semantics.four_state)
    ctx.recovery.widen(at, "wildcard case statement");
  auto selector = exprs.expression(cases.expr);
  if(!ctx.semantics.four_state && is_four_valued(selector))
    ctx.gap(at, "four-state case selector");
  if(const auto kind = exprs.aggregate_kind(cases.expr, selector))
    ctx.gap(at, id2string(*kind) + " case selector");

  // Compare predicates against true, evaluating the selector once.
  // Repeating a dynamic invalid read would give each label its own X.
  if(predicate_labels)
    capture_once(selector);
  result.id(ID_verilog_case);
  result.operands().push_back(
    predicate_labels ? true_exprt{} : std::move(selector));

  // Slang keeps the default separately. Keep its source position in the
  // typed module items, including when it precedes a matching group.
  const auto *syntax =
    s.syntax ? s.syntax->as_if<syntax::CaseStatementSyntax>() : nullptr;
  if(!syntax)
    ctx.gap(at, "case statement without source items");
  auto group = cases.items.begin();
  bool vector_label = false;
  const auto entry = procedure.unwritten_locals;
  auto unwritten = cases.defaultCase ? decltype(entry){} : entry;
  const auto add_item = [&](exprt values, const Statement &body)
  {
    exprt item{ID_case_item};
    item.operands() = {std::move(values), rtl.statement(body)};
    unwritten.merge(procedure.unwritten_locals);
    procedure.unwritten_locals = entry;
    result.operands().push_back(std::move(item));
  };
  for(const auto *item : syntax->items)
  {
    if(item->kind == syntax::SyntaxKind::DefaultCaseItem && cases.defaultCase)
      add_item(exprt{ID_default}, *cases.defaultCase);
    else if(
      item->kind == syntax::SyntaxKind::StandardCaseItem &&
      group != cases.items.end())
    {
      exprt values;
      for(const auto *label : group->expressions)
        values.operands().push_back(
          case_label(cases, *label, selector, predicate_labels, vector_label));
      add_item(std::move(values), *group->stmt);
      ++group;
    }
    else
      ctx.gap(at, "mismatched case items");
  }
  if(group != cases.items.end())
    ctx.gap(at, "mismatched case items");
  if(vector_label)
  {
    const unsignedbv_typet one{1};
    auto &operand = result.operands().front();
    operand = typecast_exprt{operand, one};
    for(std::size_t i = 1; i < result.operands().size(); ++i)
      for(auto &label : result.operands()[i].operands().front().operands())
        label = typecast_exprt::conditional_cast(label, one);
  }
  procedure.unwritten_locals = std::move(unwritten);
  qualifier(cases.check, "case");
  return finish();
}

verilog_statementt
statement_lowerert::statement(const Statement &s, bool interface_scope)
{
  const auto at = s.sourceRange.start();
  verilog_statementt result;
  if(const auto *b = s.as_if<BlockStatement>())
    return sequential_block(*b, interface_scope);
  if(const auto *loop = s.as_if<ForLoopStatement>())
    return for_loop(*loop);
  if(s.as_if<RepeatLoopStatement>() || s.as_if<ForeachLoopStatement>())
    return counted_loop(s);
  if(const auto *loop = s.as_if<WhileLoopStatement>())
    return while_loop(s, loop->cond, loop->body);
  if(const auto *loop = s.as_if<DoWhileLoopStatement>())
    return while_loop(s, loop->cond, loop->body);
  if(const auto *var = s.as_if<VariableDeclStatement>())
    return local_variable(var->symbol, false);
  if(
    s.as_if<ImmediateAssertionStatement>() ||
    s.as_if<ConcurrentAssertionStatement>())
    return sva.assertion(s, "", procedure.assertion_site(interface_scope));
  if(const auto *check = s.as_if<ProceduralCheckerStatement>())
  {
    if(
      !current.process_clock ||
      procedure.assertion_site() != assertion_sitet::procedural ||
      check->instances.empty() || procedure.gated_writes)
      ctx.gap(at, "unsupported procedural checker context");
    result.id(ID_block);
    for(const auto *instance : check->instances)
      result.operands().push_back(sva.procedural_checker(*instance));
    result.add_source_location() = location(ctx.sources, at);
    return result;
  }
  if(const auto *cond = s.as_if<ConditionalStatement>())
    return branchingt{*this, s}.lower(*cond);
  if(const auto *cases = s.as_if<PatternCaseStatement>())
    return branchingt{*this, s}.lower(*cases);
  if(const auto *cases = s.as_if<CaseStatement>())
    return branchingt{*this, s}.lower(*cases);
  if(const auto *stmts = s.as_if<StatementList>())
  {
    result.id(ID_block);
    for(const auto *stmt : stmts->list)
      result.operands().push_back(statement(*stmt, interface_scope));
  }
  else if(const auto *st = s.as_if<ExpressionStatement>())
  {
    if(const auto *invocation = st->expr.as_if<CallExpression>())
    {
      if(invocation->isSystemCall())
      {
        const auto task = invocation->getSubroutineName();
        if(
          display_task(task) || task == "$info" || task == "$warning" ||
          task == "$error" ||
          (task == "$fatal" && !ctx.design.diagnostics.enabled) ||
          formats_string(*invocation))
          return diagnostic(*invocation);
        if(task == "$value$plusargs")
          return plusarg(*invocation);
      }
      return exprs.call(*invocation, true);
    }
    return assignment(st->expr);
  }
  else if(const auto *ret = s.as_if<ReturnStatement>())
  {
    if(!procedure.subroutine)
      ctx.gap(at, "return outside subroutine");
    result.id(ID_return);
    if(ret->expr)
    {
      const auto *slot = procedure.subroutine->returnValVar;
      if(!slot)
        ctx.gap(at, "return value without function result");
      const auto &type = ctx.symbols.lookup_ref(ctx.identifiers.at(slot)).type;
      result.add_to_operands(exprs.assignment_value(*ret->expr, type));
      procedure.unwritten_locals.erase(slot);
    }
    check_subroutine_exit(at);
  }
  else if(const auto *disable = s.as_if<DisableStatement>())
  {
    const auto *target = disable->target.getSymbolReference();
    auto it = procedure.named_blocks.find(target);
    if(it == procedure.named_blocks.end())
      ctx.gap(at, "disable outside an enclosing named block");
    ctx.recovery.widen(at, "statement Disable");
    auto &block = it->second;
    block.disabled = true;
    block.unwritten.insert(
      procedure.unwritten_locals.begin(), procedure.unwritten_locals.end());
    result.id(ID_break);
    result.set(ID_named_block, block.name);
  }
  else if(s.kind == StatementKind::Break)
    result.id(ID_break);
  else if(s.kind == StatementKind::Continue)
    result.id(ID_continue);
  else if(s.kind == StatementKind::Empty)
    result.id(ID_skip);
  else if(const auto *timed = s.as_if<TimedStatement>();
          timed && ctx.design.zero_delay.count(timed))
  {
    // Used to send the whole design to native ("statement Timed").
    ctx.recovery.widen(at, "zero-delay initial assignment");
    return statement(timed->stmt, interface_scope);
  }
  else if(const auto *timed = s.as_if<TimedStatement>();
          timed && procedure.delayed_checks)
    return statement(timed->stmt, interface_scope);
  else
    ctx.gap(at, "statement " + std::string(toString(s.kind)));
  result.add_source_location() = location(ctx.sources, at);
  return result;
}

// An initial block that waits for a time delay and then only asserts, as in
// `initial begin #1ps; assert(P); end`.
static bool delayed_checks(const Statement &s, bool delayed = false)
{
  if(const auto *block = s.as_if<BlockStatement>())
    return block->blockKind == StatementBlockKind::Sequential &&
           delayed_checks(block->body, delayed);
  if(const auto *list = s.as_if<StatementList>())
    return !list->list.empty() && delayed_checks(*list->list[0], delayed) &&
           std::all_of(
             list->list.begin() + 1,
             list->list.end(),
             [](const Statement *item) { return delayed_checks(*item, true); });
  if(const auto *timed = s.as_if<TimedStatement>())
    return timed->timing.kind == TimingControlKind::Delay &&
           delayed_checks(timed->stmt, true);
  const auto *check = s.as_if<ImmediateAssertionStatement>();
  return delayed && (s.kind == StatementKind::Empty ||
                     (check && check->assertionKind == AssertionKind::Assert &&
                      !check->isDeferred));
}

namespace
{
// Symbols a node names: read and written are tracked separately, so a write
// never hides a read. Names in an assignment target (indices included)
// count as both.
struct uset
{
  bool read = false, written = false;
};
using refst = std::map<const Symbol *, uset>;

bool is_update(const UnaryExpression &u)
{
  using U = UnaryOperator;
  return u.op == U::Preincrement || u.op == U::Postincrement ||
         u.op == U::Predecrement || u.op == U::Postdecrement;
}

template <typename T>
refst refs(const T &node)
{
  refst out;
  const auto target = [&](const Expression &lhs)
  {
    lhs.visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n)
      { out[&n.symbol].read = out[&n.symbol].written = true; },
      [&](auto &, const HierarchicalValueExpression &h)
      { out[&h.symbol].read = out[&h.symbol].written = true; }));
  };
  node.visit(makeVisitor(
    [&](auto &v, const AssignmentExpression &a)
    {
      target(a.left());
      a.right().visit(v);
    },
    [&](auto &v, const UnaryExpression &u)
    {
      if(is_update(u))
        target(u.operand());
      v.visitDefault(u);
    },
    [&](auto &v, const ProceduralAssignStatement &f)
    {
      target(f.assignment);
      v.visitDefault(f);
    },
    [&](auto &, const NamedValueExpression &n) { out[&n.symbol].read = true; },
    [&](auto &, const HierarchicalValueExpression &h)
    { out[&h.symbol].read = out[&h.symbol].written = true; }));
  return out;
}

bool is_variable(const Symbol &x)
{
  return x.kind == SymbolKind::Variable || x.kind == SymbolKind::Net ||
         x.kind == SymbolKind::Port;
}

bool edge_only(const ProceduralBlockSymbol &p)
{
  const auto *timed = p.getBody().as_if<TimedStatement>();
  if(!timed)
    return false;
  const auto edge = [](const TimingControl &t)
  {
    const auto *e = t.as_if<SignalEventControl>();
    return e && e->edge != EdgeKind::None;
  };
  if(const auto *list = timed->timing.as_if<EventListControl>())
    return std::all_of(
      list->events.begin(),
      list->events.end(),
      [&](const TimingControl *t) { return edge(*t); });
  return edge(timed->timing);
}

// `#0 v = CONST;` with CONST reading no variable and calling nothing.
const TimedStatement *zero_init(const Statement &s)
{
  const auto *timed = s.as_if<TimedStatement>();
  const auto *delay = timed ? timed->timing.as_if<DelayControl>() : nullptr;
  if(!delay)
    return nullptr;
  const auto *zero =
    delay->expr.unwrapImplicitConversions().as_if<IntegerLiteral>();
  if(!zero)
    return nullptr;
  const SVInt value = zero->getValue();
  if(value.hasUnknown() || value.getActiveBits() != 0)
    return nullptr;
  const auto *expr = timed->stmt.as_if<ExpressionStatement>();
  const auto *assign =
    expr ? expr->expr.as_if<AssignmentExpression>() : nullptr;
  if(!assign || assign->isCompound() || assign->timingControl)
    return nullptr;
  const auto *target = assign->left().as_if<NamedValueExpression>();
  if(!target || target->symbol.kind != SymbolKind::Variable)
    return nullptr;
  bool constant = true;
  assign->right().visit(makeVisitor(
    [&](auto &, const NamedValueExpression &n)
    {
      constant &= n.symbol.kind == SymbolKind::Parameter ||
                  n.symbol.kind == SymbolKind::EnumValue;
    },
    [&](auto &, const HierarchicalValueExpression &) { constant = false; },
    [&](auto &, const CallExpression &) { constant = false; }));
  return constant ? timed : nullptr;
}

// A time-0 one-shot (another initial block, a variable initializer) may
// only write whole variables with values that read no variable: a plain
// destination is skipped, any other named variable (an index included),
// update, force or call rejects.
template <typename T>
bool constant_only(const T &node)
{
  bool ok = true;
  node.visit(makeVisitor(
    [&](auto &v, const AssignmentExpression &a)
    {
      if(a.isCompound() || !a.left().as_if<NamedValueExpression>())
        ok = false;
      a.right().visit(v);
    },
    [&](auto &v, const UnaryExpression &u)
    {
      ok &= !is_update(u);
      v.visitDefault(u);
    },
    [&](auto &, const ProceduralAssignStatement &) { ok = false; },
    [&](auto &, const NamedValueExpression &n)
    { ok &= !is_variable(n.symbol); },
    [&](auto &, const HierarchicalValueExpression &) { ok = false; },
    [&](auto &, const CallExpression &) { ok = false; }));
  return ok;
}

// The variable that a `#0 v = CONST;` statement writes
const Symbol &zero_target(const TimedStatement &timed)
{
  return timed.stmt.as<ExpressionStatement>()
    .expr.as<AssignmentExpression>()
    .left()
    .as<NamedValueExpression>()
    .symbol;
}

// An input, inout or ref port: driven from outside its module.
bool external(const Symbol &a)
{
  const auto *scope = a.getParentScope();
  const auto *body =
    scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
  if(body)
    for(const auto *q : body->getPortList())
      if(const auto *port = q->as_if<PortSymbol>();
         port && port->internalSymbol == &a &&
         port->direction != ArgumentDirection::Out)
        return true;
  return false;
}

// What code of a design runs at time 0, and which symbols it may observe
struct zero_delay_checkt : ASTVisitor<zero_delay_checkt, VisitFlags::AllGood>
{
  const InstanceSymbol &top;
  bool design_ok = true;
  std::set<const Symbol *> rejected;
  std::vector<std::pair<
    const ProceduralBlockSymbol *,
    std::vector<const TimedStatement *>>>
    blocks;
  // Child input port symbol -> the connected symbol in the parent.
  std::map<const Symbol *, const Symbol *> connected;
  // Plain port connections, each a continuous alias (IEEE 1800-2017
  // 23.3.3): a parent symbol -> the child input ports it drives, and a child
  // output port -> the parent symbols it drives.
  std::map<const Symbol *, std::vector<const Symbol *>> drives_input,
    drives_parent;
  // Port drivers of each parent symbol, and symbols an edge-only process
  // writes: an alias may have neither a second driver nor such a write.
  std::map<const Symbol *, std::size_t> port_drivers;
  std::set<const Symbol *> edge_written;
  // Symbols with a driver inside the design other than a plain input
  // connection (continuous assign, gate or switch terminal, output or inout
  // actual): never an event origin.
  std::set<const Symbol *> driven;
  std::vector<const TimingControl *> events;

  explicit zero_delay_checkt(const InstanceSymbol &top) : top(top)
  {
  }

  template <typename T>
  void reject(const T &node)
  {
    for(const auto &[x, use] : refs(node))
      rejected.insert(x);
  }
  template <typename T>
  void reject_written(const T &node)
  {
    for(const auto &[x, use] : refs(node))
      if(use.written)
        rejected.insert(x);
  }
  void event(const TimingControl &);
  void connection(const InstanceSymbol &, const PortConnection &);
  void initial(const ProceduralBlockSymbol &);
  bool top_input(const Symbol *) const;
  bool edge_of_top_input(const TimingControl &) const;
  bool undisturbed(
    const Symbol &,
    const std::map<const Symbol *, std::size_t> &writes);

  void handle(const GenerateBlockSymbol &block)
  {
    if(!block.isUninstantiated)
      visitDefault(block);
  }
  void handle(const InstanceSymbol &instance)
  {
    for(const auto *c : instance.getPortConnections())
      connection(instance, *c);
    visitDefault(instance);
  }
  void handle(const PrimitiveInstanceSymbol &primitive)
  {
    // A gate or switch terminal is a further driver or reader.
    for(const auto *e : primitive.getPortConnections())
      if(e)
        for(const auto &[x, use] : refs(*e))
        {
          rejected.insert(x);
          driven.insert(x);
        }
    visitDefault(primitive);
  }
  void handle(const TimedStatement &t)
  {
    event(t.timing);
    visitDefault(t);
  }
  void handle(const ClockingAssertionExpr &c)
  {
    event(c.clocking);
    visitDefault(c);
  }
  void handle(const ClockingEventExpression &c)
  {
    event(c.timingControl);
    visitDefault(c);
  }
  void handle(const ClockingBlockSymbol &c)
  {
    event(c.getEvent());
    visitDefault(c);
  }
  void handle(const CallExpression &call)
  {
    if(!call.isSystemCall())
      for(const auto *arg : call.arguments())
        reject(*arg);
    visitDefault(call);
  }
  void handle(const HierarchicalValueExpression &h)
  {
    rejected.insert(&h.symbol);
    visitDefault(h);
  }
  void handle(const SubroutineSymbol &sub)
  {
    reject(sub.getBody());
  }
  void handle(const VariableSymbol &var)
  {
    if(const auto *init = var.getInitializer())
    {
      reject(*init);
      design_ok &= constant_only(*init);
    }
    visitDefault(var);
  }
  void handle(const NetSymbol &net)
  {
    // A net initializer is a continuous assignment: reads are allowed.
    if(const auto *init = net.getInitializer())
      reject_written(*init);
    visitDefault(net);
  }
  void handle(const ContinuousAssignSymbol &c)
  {
    if(const auto *a = c.getAssignment().as_if<AssignmentExpression>())
      for(const auto &[x, use] : refs(*a))
        if(use.written)
        {
          rejected.insert(x);
          driven.insert(x);
        }
    visitDefault(c);
  }
  void handle(const ProceduralBlockSymbol &);
};

void zero_delay_checkt::event(const TimingControl &t)
{
  if(const auto *list = t.as_if<EventListControl>())
    for(const auto *e : list->events)
      event(*e);
  else if(!t.as_if<DelayControl>() && !t.as_if<ImplicitEventControl>())
    events.push_back(&t);
}

void zero_delay_checkt::connection(
  const InstanceSymbol &instance,
  const PortConnection &c)
{
  const auto *e = c.getExpression();
  const auto *port = c.port.as_if<PortSymbol>();
  const bool in = port && port->direction == ArgumentDirection::In;
  const bool out = port && port->direction == ArgumentDirection::Out;
  if(!e)
  {
    // An unconnected child output has no plain parent actual.
    if(&instance != &top && out && port->internalSymbol)
      rejected.insert(port->internalSymbol);
    return;
  }
  const Expression *actual = e;
  if(const auto *a = e->as_if<AssignmentExpression>(); a && out)
    actual = &a->left();
  const auto *n =
    actual->unwrapImplicitConversions().as_if<NamedValueExpression>();
  if(n && port && port->internalSymbol && (in || out))
  {
    if(in)
    {
      connected[port->internalSymbol] = &n->symbol;
      drives_input[&n->symbol].push_back(port->internalSymbol);
    }
    else
    {
      drives_parent[port->internalSymbol].push_back(&n->symbol);
      ++port_drivers[&n->symbol];
    }
    return;
  }
  // Any other connection (an expression, inout, ref, interface)
  // rejects everything it names, and the port itself.
  for(const auto &[x, use] : refs(*e))
  {
    rejected.insert(x);
    if(!in)
      driven.insert(x);
  }
  if(port && port->internalSymbol)
    rejected.insert(port->internalSymbol);
}

void zero_delay_checkt::initial(const ProceduralBlockSymbol &p)
{
  const auto &body = p.getBody();
  std::vector<const Statement *> list{&body};
  if(const auto *block = body.as_if<BlockStatement>();
     block && !block->blockSymbol &&
     block->blockKind == StatementBlockKind::Sequential)
  {
    list = {&block->body};
    if(const auto *items = block->body.as_if<StatementList>())
      list.assign(items->list.begin(), items->list.end());
  }
  std::vector<const TimedStatement *> inits;
  for(const auto *statement : list)
    if(const auto *init = zero_init(*statement))
      inits.push_back(init);
  if(!inits.empty() && inits.size() == list.size())
    blocks.emplace_back(&p, std::move(inits));
  else
  {
    reject(body);
    design_ok &= constant_only(body);
  }
}

void zero_delay_checkt::handle(const ProceduralBlockSymbol &p)
{
  const auto &body = p.getBody();
  const auto kind = p.procedureKind;
  if(kind == ProceduralBlockKind::Initial)
    initial(p);
  else if(
    !p.isFromAssertion &&
    (edge_only(p) && (kind == ProceduralBlockKind::Always ||
                      kind == ProceduralBlockKind::AlwaysFF)))
  {
    // Edge-only processes act on transitions: any use is allowed.
    for(const auto &[x, use] : refs(body))
      if(use.written)
        edge_written.insert(x);
  }
  else if(
    !p.isFromAssertion &&
    (kind == ProceduralBlockKind::AlwaysComb ||
     kind == ProceduralBlockKind::AlwaysLatch ||
     (kind == ProceduralBlockKind::Always && body.as_if<TimedStatement>() &&
      body.as<TimedStatement>().timing.as_if<ImplicitEventControl>())))
    reject_written(body);
  else
    reject(body);
  visitDefault(p);
}

bool zero_delay_checkt::top_input(const Symbol *x) const
{
  for(std::size_t depth = 0; x && depth < 64; ++depth)
  {
    // No hop may be driven inside the design (a coerced input port).
    if(driven.count(x) || port_drivers.count(x))
      return false;
    for(const auto *port : top.body.getPortList())
      if(const auto *p = port->as_if<PortSymbol>();
         p && p->internalSymbol == x && p->direction == ArgumentDirection::In)
        return true;
    const auto it = connected.find(x);
    x = it == connected.end() ? nullptr : it->second;
  }
  return false;
}

bool zero_delay_checkt::edge_of_top_input(const TimingControl &t) const
{
  const auto *e = t.as_if<SignalEventControl>();
  const auto *n =
    e ? e->expr.unwrapImplicitConversions().as_if<NamedValueExpression>()
      : nullptr;
  return e && !e->iffCondition &&
         (e->edge == EdgeKind::PosEdge || e->edge == EdgeKind::NegEdge) && n &&
         top_input(&n->symbol);
}

// Whether no time-0 code can tell the write of `x` from an initial value.
// Each variable is written by one `#0` statement in the whole design.
bool zero_delay_checkt::undisturbed(
  const Symbol &x,
  const std::map<const Symbol *, std::size_t> &writes)
{
  const auto *scope = x.getParentScope();
  const auto *body =
    scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
  // x itself may be an output port (not input, inout or ref).
  bool ok = body &&
            body->getDefinition().definitionKind == DefinitionKind::Module &&
            !external(x) && writes.at(&x) == 1 && !port_drivers.count(&x) &&
            !x.as<VariableSymbol>().getInitializer();
  // The alias closure through plain port connections: every symbol in it
  // obeys the same rules as x (no write but x's own #0, no initializer).
  std::set<const Symbol *> seen{&x};
  std::vector<const Symbol *> work{&x};
  while(!work.empty())
  {
    const auto *a = work.back();
    work.pop_back();
    ok &= !rejected.count(a);
    if(a != &x)
    {
      const auto *var = a->as_if<VariableSymbol>();
      const auto *net = a->as_if<NetSymbol>();
      ok &= (var && !var->getInitializer()) || (net && !net->getInitializer());
      // Exactly one driver: the port connection that made it an alias.
      ok &= !writes.count(a) && !edge_written.count(a) &&
            port_drivers[a] + external(*a) == 1;
    }
    for(const auto *next : drives_input[a])
      if(seen.insert(next).second)
        work.push_back(next);
    for(const auto *next : drives_parent[a])
      if(seen.insert(next).second)
        work.push_back(next);
  }
  return ok;
}
} // namespace

// `#0 v = CONST;` statements, from initial blocks made only of such
// statements, run in the inactive region of time 0. They lower as plain
// initial assignments only where no time-0 code can tell the difference:
// each v is a module variable (or its module's output port) without
// declaration initializer, referenced elsewhere only inside edge-only
// processes or read by continuous assigns and always_comb / always_latch /
// always @*. A plain port connection is a continuous alias: the child input
// port v drives, and the parent net v drives as an output port, obey the
// same rules and are never written otherwise. Every other initial block and
// variable initializer reads no variable and calls nothing; and every event
// control in the design is a plain edge of a top-level input port that no
// gate, continuous assign or port actual drives inside the design. A
// primitive terminal or an unconnected child output rejects what it names.
void design_indext::index_zero_delay(
  const InstanceSymbol &top,
  const Compilation &compilation)
{
  zero_delay_checkt check{top};
  top.visit(check);
  // Slang keeps a default disable only on the compilation, not as a member.
  for(const auto &[scope, condition] : compilation.getDefaultDisableMap())
    if(condition)
      check.reject(*condition);
  // Every event control: a plain edge of a top-level input port.
  for(const auto *t : check.events)
    check.design_ok &= check.edge_of_top_input(*t);
  if(!check.design_ok)
    return;
  std::map<const Symbol *, std::size_t> writes;
  for(const auto &[block, inits] : check.blocks)
    for(const auto *timed : inits)
      ++writes[&zero_target(*timed)];
  for(const auto &[block, inits] : check.blocks)
  {
    bool ok = true;
    for(const auto *timed : inits)
      ok &= check.undisturbed(zero_target(*timed), writes);
    if(ok)
      zero_delay.insert(inits.begin(), inits.end());
  }
}

const SignalEventControl &module_contextt::posedge(
  const lowering_contextt &ctx,
  const TimingControl &timing) const
{
  const auto *event = timing.as_if<SignalEventControl>();
  const auto *signal = process_edge(timing);
  if(ctx.design.gated(timing))
    ctx.timing_gap(timing.sourceRange.start(), "event on a gated clock");
  if(
    !signal || signal->kind == SymbolKind::Parameter ||
    (clock && !ctx.design.same_clock(clock, ctx.design.canonical(signal))))
    ctx.timing_gap(timing.sourceRange.start(), "non-single-clock posedge");
  return *event;
}

exprt statement_lowerert::event_term(const TimingControl &timing) const
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(!event)
    ctx.timing_gap(
      timing.sourceRange.start(),
      "timing control " + std::string(toString(timing.kind)));
  if(event->iffCondition || event->edge == EdgeKind::BothEdges)
    ctx.timing_gap(timing.sourceRange.start(), "qualified sensitivity event");

  if(const auto *clock = process_edge(timing); ctx.design.clocks && clock)
  {
    // A gated edge must have been lowered with its enable by gated_statement.
    if(ctx.design.clocks->data_use(event->expr))
      ctx.timing_gap(
        timing.sourceRange.start(), "unsupported gated clock event");
    const auto *source = ctx.design.canonical(clock);
    return node(
      ID_posedge,
      bool_typet{},
      {ctx.symbols.lookup_ref(ctx.identifiers.at(source)).symbol_expr()});
  }
  auto signal = exprs.expression(event->expr);
  if(event->edge == EdgeKind::None)
  {
    // A change to an operand need not change a compound expression.
    // The read-set proof below requires a direct signal or static slice.
    if(ctx.semantics.multi_clock)
    {
      EvalContext eval(current.names.scope->asSymbol());
      ValuePath path(event->expr, eval);
      if(!path.rootSymbol() || !path.isFullyStatic())
        ctx.gap(timing.sourceRange.start(), "compound level sensitivity");
    }
    return signal;
  }
  return node(
    event->edge == EdgeKind::PosEdge ? ID_posedge : ID_negedge,
    bool_typet{},
    {std::move(signal)});
}

bool statement_lowerert::covers(
  const bit_rangest &ranges,
  uint64_t first,
  uint64_t last)
{
  for(const auto &[lo, hi] : ranges)
  {
    if(lo > first)
      break;
    if(hi >= last)
      return true;
    first = std::max(first, hi + 1);
  }
  return false;
}

verilog_statementt statement_lowerert::timed_body(const TimedStatement &timed)
{
  if(
    procedure.process->procedureKind != ProceduralBlockKind::Always ||
    timed.timing.kind == TimingControlKind::ImplicitEvent ||
    !level_sensitive(timed.timing))
    return statement(timed.stmt, true);

  // Only reads of entry values depend on the event list. Reuse the
  // existing checks for a full blocking assignment on every path.
  EvalContext eval(current.names.scope->asSymbol());
  std::map<const Symbol *, bit_rangest> listed;
  // A dynamic select or a whole reference on either side retains the
  // symbol-level check. ValuePath also visits reads in the selectors.
  const auto selected = [](const ValuePath &path)
  { return path.isFullyStatic() && path.fullExpr != path.rootExpr; };
  const auto visit_paths = [&](const auto &node, auto visit)
  {
    auto visitor = makeVisitor([&](auto &, const Expression &e)
                               { ValuePath::visitPaths(e, eval, visit); });
    node.visit(visitor);
  };
  visit_paths(
    timed.timing,
    [&](const ValuePath &path)
    {
      if(const auto *s = path.rootSymbol())
        listed[s].insert(
          selected(path) ? path.lspBounds
                         : std::pair<uint64_t, uint64_t>{0, UINT64_MAX});
    });
  visit_paths(
    timed.stmt,
    [&](const ValuePath &path)
    {
      const auto *s = path.rootSymbol();
      if(!s || (s->kind != SymbolKind::Net && s->kind != SymbolKind::Variable))
        return;
      const auto scope = s->getParentScope()->asSymbol().kind;
      if(
        scope != SymbolKind::InstanceBody && scope != SymbolKind::GenerateBlock)
        return;
      const auto it = listed.find(s);
      const auto [lo, hi] = path.lspBounds;
      if(it != listed.end() && (!selected(path) || covers(it->second, lo, hi)))
        procedure.covered_reads.insert(path.rootExpr);
      else
        procedure.unwritten_locals.insert(s);
    });
  const ScopeGuard clear(
    [&]
    {
      procedure.unwritten_locals.clear();
      procedure.covered_reads.clear();
    });
  return statement(timed.stmt, true);
}

exprt statement_lowerert::legacy_event(const TimingControl &timing) const
{
  if(timing.kind == TimingControlKind::ImplicitEvent)
    return typecast_exprt{exprt{ID_verilog_star_event, typet{}}, bool_typet{}};
  if(timing.syntax && timing.syntax->kind == syntax::SyntaxKind::EventControl)
    return boolean(event_term(timing));

  exprt::operandst terms;
  if(const auto *list = timing.as_if<EventListControl>())
  {
    for(const auto *event : list->events)
      terms.push_back(event_term(*event));
  }
  else
    terms.push_back(event_term(timing));
  return node(ID_verilog_event, bool_typet{}, std::move(terms));
}

namespace
{
const Symbol *edge_signal(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(
    !event || event->iffCondition || event->edge == EdgeKind::None ||
    event->edge == EdgeKind::BothEdges ||
    event->expr.kind != ExpressionKind::NamedValue ||
    event->expr.type->getBitWidth() != 1)
    return nullptr;
  const auto *signal = event->expr.getSymbolReference();
  return signal && signal->kind != SymbolKind::Parameter ? signal : nullptr;
}

} // namespace

// Match a one-bit edge test without stripping explicit casts or accepting
// unknown comparison bits. Each inversion reverses the required polarity.
const Symbol *reset_test(const Expression &e, bool active_high)
{
  if(const auto *u = e.as_if<UnaryExpression>();
     u &&
     (u->op == UnaryOperator::LogicalNot || u->op == UnaryOperator::BitwiseNot))
    return reset_test(u->operand(), !active_high);
  if(const auto *b = e.as_if<BinaryExpression>();
     b && (b->op == BinaryOperator::Equality ||
           b->op == BinaryOperator::CaseEquality))
  {
    const auto *literal =
      b->right().unwrapImplicitConversions().as_if<IntegerLiteral>();
    if(!literal)
      return nullptr;
    const SVInt value = literal->getValue();
    const auto &signal = b->left().unwrapImplicitConversions();
    if(
      value.hasUnknown() || value.getActiveBits() > 1 ||
      (b->left().type->isSigned() && b->left().type->getBitWidth() > 1 &&
       signal.type->isSigned() && value.getActiveBits()))
      return nullptr;
    return reset_test(signal, active_high == (value.getActiveBits() == 1));
  }
  return active_high && e.kind == ExpressionKind::NamedValue
           ? e.getSymbolReference()
           : nullptr;
}

// Preserve polarity and the complete level expression. The RTL builder
// follows the actual port bindings and validates the settled input cone.
exprt statement_lowerert::explicit_event(const TimedStatement &timed) const
{
  const auto at = timed.timing.sourceRange.start();
  const auto *list = timed.timing.as_if<EventListControl>();
  if(!list)
    return node(
      ID_verilog_event, bool_typet{}, {exprs.sampling_edge(timed.timing)});
  if(list->events.size() != 2)
    ctx.gap(at, "multiple asynchronous controls in --slang-multi-clock");

  // Match the outer test, independently of list order. Pass the clock
  // first and the assertion edge second, keeping the original body.
  const Statement *body = &timed.stmt;
  while(const auto *block = body->as_if<BlockStatement>())
  {
    body = &block->body;
    if(const auto *items = body->as_if<StatementList>();
       items && !items->list.empty())
      body = items->list.front();
  }
  const auto *test = body->as_if<ConditionalStatement>();
  if(
    !test || !test->ifFalse || test->conditions.size() != 1 ||
    test->conditions[0].pattern)
    ctx.gap(at, "noncanonical asynchronous reset");
  for(unsigned i : {0u, 1u})
  {
    const auto &reset = *list->events[i];
    const auto *signal = edge_signal(reset);
    if(
      signal &&
      signal == reset_test(
                  *test->conditions[0].expr,
                  reset.as<SignalEventControl>().edge == EdgeKind::PosEdge))
      return node(
        ID_verilog_event,
        bool_typet{},
        {exprs.sampling_edge(*list->events[1 - i]),
         exprs.sampling_edge(reset)});
  }
  ctx.gap(at, "asynchronous reset test does not match its assertion edge");
}

// A signal declared by an input port of its module, without an expression.
bool direct_input(const Symbol &signal)
{
  const auto *scope = signal.getParentScope();
  const auto *body =
    scope ? scope->asSymbol().as_if<InstanceBodySymbol>() : nullptr;
  if(body)
    for(const auto *p : body->getPortList())
      if(const auto *port = p->as_if<PortSymbol>();
         port && port->internalSymbol == &signal &&
         port->direction == ArgumentDirection::In && !port->getInternalExpr())
        return true;
  return false;
}

static bool plain_declaration(const Statement &stmt)
{
  const auto *decl = stmt.as_if<VariableDeclStatement>();
  return decl && !decl->symbol.getInitializer();
}

// Consume each reset edge exactly once in if/else priority order. The
// remaining edge must be the clock, regardless of sensitivity list order.
std::optional<async_resett>
async_reset(const TimedStatement &timed, bool allow_negedge)
{
  const auto *list = timed.timing.as_if<EventListControl>();
  if(!list || list->events.size() < 2)
    return {};
  std::map<const Symbol *, const SignalEventControl *> pending;
  for(const auto *event : list->events)
  {
    const auto *signal = edge_signal(*event);
    if(
      !signal ||
      !pending.emplace(signal, &event->as<SignalEventControl>()).second)
      return {};
  }

  async_resett result{};
  std::set<const Symbol *> loop_vars;
  // The reset edge runs this arm once more than the cycle model does.
  auto stable = makeVisitor(
    [&](auto &v, const ForLoopStatement &loop)
    {
      if(const auto [var, init] = loop_initializer(loop); var && init)
        loop_vars.insert(var);
      v.visitDefault(loop);
    },
    [&](auto &v, const AssignmentExpression &a)
    {
      if(a.op)
        a.left().visit(v);
      a.right().visit(v);
    },
    [&](auto &, const ValueExpressionBase &e)
    {
      result.governed &= e.symbol.kind == SymbolKind::Parameter ||
                         e.symbol.kind == SymbolKind::EnumValue ||
                         loop_vars.count(&e.symbol);
    },
    [&](auto &v, const CallExpression &call)
    {
      result.governed &= call.isSystemCall();
      v.visitDefault(call);
    });
  const auto consume = [&](auto &&self, const Expression &condition) -> bool
  {
    if(const auto *b = condition.as_if<BinaryExpression>();
       b && (b->op == BinaryOperator::LogicalOr ||
             b->op == BinaryOperator::BinaryOr))
      return self(self, b->left()) && self(self, b->right());
    for(bool high : {true, false})
    {
      const auto *signal = reset_test(condition, high);
      auto it = pending.find(signal);
      if(
        it != pending.end() &&
        (it->second->edge == EdgeKind::PosEdge) == high)
      {
        result.resets.push_back(signal);
        pending.erase(it);
        return true;
      }
    }
    return false;
  };
  const Statement *body = &timed.stmt;
  while(pending.size() > 1)
  {
    if(!body)
      return {};
    while(const auto *block = body->as_if<BlockStatement>())
    {
      result.canonical &= block->blockKind == StatementBlockKind::Sequential;
      body = &block->body;
      if(const auto *items = body->as_if<StatementList>())
      {
        // Declarations without an initializer have no effect.
        auto item = items->list.begin();
        while(item != items->list.end() && plain_declaration(**item))
          ++item;
        if(item == items->list.end())
          return {};
        body = *item;
        result.canonical &= ++item == items->list.end();
      }
    }
    const auto *test = body->as_if<ConditionalStatement>();
    if(
      !test || test->conditions.size() != 1 || test->conditions[0].pattern ||
      !consume(consume, *test->conditions[0].expr))
      return {};
    result.tests.push_back(test);
    test->ifTrue.visit(stable);
    body = test->ifFalse;
  }
  result.governed &= result.canonical;
  if(
    pending.empty() ||
    (!allow_negedge && pending.begin()->second->edge != EdgeKind::PosEdge))
    return {};
  result.clock = pending.begin()->first;
  result.edge = pending.begin()->second;
  result.canonical &= body != nullptr;
  return result;
}

const Symbol *process_edge(const TimingControl &timing)
{
  const auto *event = timing.as_if<SignalEventControl>();
  if(
    !event || event->edge != EdgeKind::PosEdge || event->iffCondition ||
    event->expr.type->getBitWidth() != 1)
    return nullptr;
  // A typed checker input can insert a scalar conversion
  // between bit and logic. It preserves the edge in the cycle model.
  const Expression *signal = &event->expr;
  if(const auto *cast = signal->as_if<ConversionExpression>();
     cast &&
     (!cast->syntax ||
      cast->syntax->kind == syntax::SyntaxKind::IdentifierName) &&
     cast->type->isScalar() && cast->operand().type->isScalar())
    signal = &cast->operand();
  const auto *ref = signal->as_if<ValueExpressionBase>();
  if(
    !ref || (signal->kind == ExpressionKind::HierarchicalValue &&
             !interface_member(ref->symbol)))
    return nullptr;
  if(const auto *port = ref->symbol.as_if<ModportPortSymbol>())
  {
    const auto *connection = port->getConnectionExpr();
    return connection && connection->kind == ExpressionKind::NamedValue
             ? connection->getSymbolReference()
             : nullptr;
  }
  return &ref->symbol;
}

void statement_lowerert::latch_targets(
  const ProceduralBlockSymbol &p,
  const Statement &body,
  std::set<const ValueSymbol *> &retained) const
{
  const bool legacy = p.procedureKind == ProceduralBlockKind::Always;

  // An initialized block-local index needs no entry value, even if the
  // loop is guarded. A use outside that loop can still need real storage.
  const auto private_index = [&](const ValueSymbol &symbol)
  {
    bool used = false;
    body.visit(makeVisitor(
      [&](auto &v, const ForLoopStatement &loop)
      {
        const auto [var, init] = loop_initializer(loop);
        if(var == &symbol && init)
          return init->visit(v);
        v.visitDefault(loop);
      },
      [&](auto &, const NamedValueExpression &ref)
      { used |= &ref.symbol == &symbol; }));
    return !used;
  };
  std::erase_if(
    retained,
    [&](const ValueSymbol *s) {
      return s->getParentScope()->isProceduralContext() && private_index(*s);
    });

  // Slang tracks the longest static prefix of a variable select. For loop
  // writes this can mean either the entire object or just the lanes visited.
  // Keep the default unless an unconditional store proves complete coverage.
  bool guarded = false, in_loop = false, jumps = false;
  std::set<const ValueSymbol *> complete;
  body.visit(makeVisitor(
    [&](auto &v, const ForLoopStatement &loop)
    {
      const bool outer = std::exchange(in_loop, true);
      const bool saved = guarded;
      if(legacy && !guarded)
      {
        if(const auto [var, init] = loop_initializer(loop); var && init)
          complete.insert(var);
        EvalContext eval(p);
        guarded = !enter_loop(loop, eval);
        if(!guarded)
          if(const auto *target = filled_target(loop, eval, ctx.design))
            complete.insert(target);
      }
      loop.body.visit(v);
      guarded = saved;
      in_loop = outer;
    },
    [&](auto &, const ExpressionStatement &stmt)
    {
      const auto *a = stmt.expr.as_if<AssignmentExpression>();
      if(!a)
        return;
      // A member reference names the field, but the retained state must
      // include all siblings and overlapping union views of its root.
      EvalContext eval(p);
      const auto *target = ValuePath(a->left(), eval).rootSymbol();
      if(!target || target->kind != SymbolKind::Variable)
      {
        if(!legacy)
          ctx.gap(stmt.sourceRange.start(), "always_latch assignment target");
        return;
      }
      if(target->getParentScope() != p.getParentScope())
        return;
      const bool whole = a->left().kind == ExpressionKind::NamedValue;
      // A dynamic index can make the static prefix the entire array.
      // Writing one element does not initialize its siblings.
      const auto &type = target->getType();
      if(
        !legacy || (in_loop && (!whole || jumps)) ||
        (!whole &&
         (type.isUnpackedArray() || type.isStruct() || type.isUnion())))
        retained.insert(target);
      if(!legacy || guarded || a->op)
        return;
      if(whole)
        complete.insert(target);
      else if(const auto *item = a->left().as_if<ElementSelectExpression>();
              item && item->value().kind == ExpressionKind::NamedValue)
      {
        const auto *index = item->selector().as_if<NamedValueExpression>();
        if(
          index && index->symbol.kind == SymbolKind::Iterator &&
          index->symbol.as<IteratorSymbol>().arrayType.getFixedRange() ==
            item->value().type->getFixedRange())
          complete.insert(target);
      }
    },
    [&](auto &v, const std::derived_from<Statement> auto &stmt)
    {
      const bool saved = guarded, outer = in_loop;
      if(
        stmt.kind == StatementKind::Disable ||
        stmt.kind == StatementKind::Break ||
        stmt.kind == StatementKind::Continue)
        jumps = true;
      // A fixed-size foreach visits every index. Other loop forms may
      // skip the body or visit only part of the destination.
      if(stmt.kind == StatementKind::ForeachLoop)
        in_loop = true;
      else if(
        stmt.kind != StatementKind::Block && stmt.kind != StatementKind::List)
      {
        guarded = true;
        if(
          stmt.kind == StatementKind::RepeatLoop ||
          stmt.kind == StatementKind::WhileLoop ||
          stmt.kind == StatementKind::DoWhileLoop)
          in_loop = true;
      }
      v.visitDefault(stmt);
      guarded = saved;
      in_loop = outer;
    }));
  // A jump can bypass a syntactically unconditional store.
  if(!jumps)
    for(const auto *target : complete)
      retained.erase(target);
}

// At frame t, run the ordered block with each output defaulted to its
// saved value. Sample the resulting visible outputs for frame t+1. The RTL
// builder uses a posedge guard as the marker for a per-transition update.
void statement_lowerert::latch(
  const ProceduralBlockSymbol &p,
  const std::map<irep_idt, irep_idt> &targets)
{
  procedure.process = &p;
  const ScopeGuard clear_process([&] { procedure.process = nullptr; });
  const auto loc = location(ctx.sources, p.location);
  verilog_statementt visible{ID_block}, save{ID_block};
  for(const auto &[id, storage] : targets)
  {
    auto q = ctx.symbols.lookup_ref(id).symbol_expr();
    auto saved = ctx.symbols.lookup_ref(storage).symbol_expr();
    visible.add_to_operands(
      verilog_statementt{ID_verilog_blocking_assign, {q, saved}, loc});
    save.add_to_operands(
      verilog_statementt{ID_verilog_non_blocking_assign, {saved, q}, loc});
  }
  const auto *timed = p.getBody().as_if<TimedStatement>();
  if(timed)
    legacy_event(timed->timing); // Keep the usual sensitivity checks.
  visible.add_to_operands(
    timed ? timed_body(*timed) : statement(p.getBody(), true));
  auto &items = current.items.module_items();
  auto &comb = items.emplace_back(ID_verilog_always_comb);
  comb.add_source_location() = loc;
  comb.add_to_operands(std::move(visible));
  auto &ff = items.emplace_back(ID_verilog_always_ff);
  ff.add_source_location() = loc;
  ff.add_to_operands(verilog_statementt{
    ID_event_guard,
    {node(ID_posedge, bool_typet{}, {true_exprt{}}), std::move(save)},
    loc});
}

// Frame zero samples the first posedge. A wait for N edges resumes in
// frame N-1, and its NBA becomes visible in frame N. Saturate after the
// last action so a finite initial process never starts a second time.
void statement_lowerert::timed_initial(
  const ProceduralBlockSymbol &p,
  const TimingControl &event)
{
  current.posedge(ctx, event);
  const auto *clock = ctx.design.canonical(process_edge(event));
  if(
    !sva.shared_clock(clock) ||
    !ctx.design.top_inputs.count(ctx.design.input_origins.at(clock)))
    ctx.timing_gap(p.location, "unverified initial process clock");
  current.clock = clock;
  const auto loc = location(ctx.sources, p.location);
  const auto temp = [&](const typet &type)
  {
    auto symbol = current.named_symbol(
      ctx,
      "$initial$" + std::to_string(ctx.symbols.symbols.size()),
      type,
      p.location);
    symbol.is_lvalue = true;
    const auto value = symbol.symbol_expr();
    ctx.add(std::move(symbol));
    return value;
  };
  const unsignedbv_typet type{std::bit_width(loop_limit)};
  const auto step = temp(type);
  verilog_statementt init{ID_block}, actions{ID_block};
  unsigned tick = 0, last = 0;
  const auto after = [&](const Expression &count) -> unsigned
  {
    const auto n = exprs.integer_constant(count);
    if(!n || *n < 0 || *n > loop_limit - tick || has_effect(count, false))
      ctx.gap(
        count.sourceRange.start(),
        "initial delay outside constant range 0..4096");
    return tick + *n;
  };
  const auto emit = [&](unsigned first, unsigned end, verilog_statementt action)
  {
    if(!first)
      return init.add_to_operands(std::move(action));
    last = std::max(last, end);
    const auto low = from_integer(first - 1, type);
    exprt guard = equal_exprt{step, low};
    if(first != end)
      guard = and_exprt{
        binary_relation_exprt{step, ID_ge, low},
        binary_relation_exprt{step, ID_lt, from_integer(end, type)}};
    actions.add_to_operands(
      verilog_statementt{ID_if, {guard, std::move(action)}, loc});
  };
  const auto lower = [&](auto &&self, const Statement &s) -> void
  {
    if(const auto *block = s.as_if<BlockStatement>();
       block && block->blockKind == StatementBlockKind::Sequential &&
       !block->blockSymbol)
      return self(self, block->body);
    if(const auto *list = s.as_if<StatementList>())
    {
      for(const auto *item : list->list)
        self(self, *item);
      return;
    }
    if(const auto *t = s.as_if<TimedStatement>())
    {
      if(const auto *delay = t->timing.as_if<CycleDelayControl>())
      {
        // ##0 synchronizes to the current clocking event (the next
        // event if this initial process has not reached an edge yet).
        tick = std::max(1u, after(delay->expr));
        return self(self, t->stmt);
      }
    }
    if(const auto *loop = s.as_if<RepeatLoopStatement>())
      if(const auto *t = loop->body.as_if<TimedStatement>();
         t && t->timing.kind == TimingControlKind::SignalEvent)
      {
        const auto end = after(loop->count);
        if(end > tick && t->stmt.kind != StatementKind::Empty)
          emit(tick + 1, end, statement(t->stmt));
        tick = end;
        return;
      }
    if(const auto *e = s.as_if<ExpressionStatement>())
      if(const auto *a = e->expr.as_if<AssignmentExpression>();
         a && a->timingControl && a->isNonBlocking() &&
         a->left().as_if<NamedValueExpression>())
        if(const auto *wait = a->timingControl->as_if<RepeatedEventControl>())
        {
          // An intra-assignment NBA samples now and does not suspend
          // the caller. Only whole variables have a fixed destination.
          const auto end = after(wait->expr);
          auto lhs = exprs.expression(a->left(), true);
          auto rhs = exprs.assignment_rhs(*a, lhs.type());
          if(end != tick)
          {
            auto saved = temp(lhs.type());
            if(!tick)
              actions.add_to_operands(verilog_statementt{
                ID_verilog_non_blocking_assign, {saved, saved}, loc});
            emit(
              tick,
              tick,
              verilog_statementt{
                tick ? ID_verilog_non_blocking_assign
                     : ID_verilog_blocking_assign,
                {saved, rhs},
                loc});
            rhs = saved;
          }
          emit(
            end,
            end,
            verilog_statementt{
              ID_verilog_non_blocking_assign, {lhs, rhs}, loc});
          return;
        }
    if(s.kind != StatementKind::Empty)
      emit(tick, tick, statement(s));
  };
  lower(lower, p.getBody());
  auto &items = current.items.module_items();
  if(last)
  {
    init.add_to_operands(verilog_statementt{
      ID_verilog_blocking_assign, {step, from_integer(0, type)}, loc});
    actions.add_to_operands(verilog_statementt{
      ID_if,
      {binary_relation_exprt{step, ID_lt, from_integer(last, type)},
       verilog_statementt{
         ID_verilog_non_blocking_assign,
         {step, plus_exprt{step, from_integer(1, type)}},
         loc}},
      loc});
    auto &ff = items.emplace_back(ID_verilog_always_ff);
    ff.add_source_location() = loc;
    ff.add_to_operands(
      verilog_statementt{ID_event_guard, {event_term(event), actions}, loc});
  }
  auto &initial = items.emplace_back(ID_initial);
  initial.add_source_location() = loc;
  initial.add_to_operands(std::move(init));
}

// Drive EDGE: high in a cycle in which one of the resets is active and was not
// in the cycle before.
void statement_lowerert::reset_edge(
  const symbol_exprt &edge,
  const TimedStatement &timed,
  const SignalEventControl &clock,
  const source_locationt &loc)
{
  auto &items = current.items.module_items();
  verilog_statementt init{ID_block}, save{ID_block};
  exprt::operandst edges;
  for(const auto *event : timed.timing.as<EventListControl>().events)
  {
    if(event == &clock)
      continue;
    const auto &control = event->as<SignalEventControl>();
    auto active = boolean(exprs.expression(control.expr));
    if(control.edge == EdgeKind::NegEdge)
      active = not_exprt{std::move(active)};
    auto symbol = ctx.symbols.lookup_ref(edge.identifier());
    for(auto *name : {&symbol.name, &symbol.base_name, &symbol.pretty_name})
      *name = id2string(*name) + "$" + std::to_string(edges.size());
    symbol.is_lvalue = true;
    const auto before = symbol.symbol_expr();
    ctx.add(std::move(symbol));
    init.add_to_operands(verilog_statementt{
      ID_verilog_blocking_assign, {before, false_exprt{}}, loc});
    save.add_to_operands(verilog_statementt{
      ID_verilog_non_blocking_assign, {before, active}, loc});
    edges.push_back(and_exprt{active, not_exprt{before}});
  }
  auto &initial = items.emplace_back(ID_initial);
  initial.add_source_location() = loc;
  initial.add_to_operands(std::move(init));
  auto &ff = items.emplace_back(ID_verilog_always_ff);
  ff.add_source_location() = loc;
  ff.add_to_operands(verilog_statementt{
    ID_event_guard,
    {node(
       ID_verilog_event,
       bool_typet{},
       {node(ID_posedge, bool_typet{}, {true_exprt{}})}),
     std::move(save)},
    loc});
  auto &assign = items.emplace_back(ID_continuous_assign);
  assign.add_source_location() = loc;
  assign.add_to_operands(equal_exprt{edge, disjunction(edges)});
}

void statement_lowerert::process(const ProceduralBlockSymbol &p)
{
  auto at = p.location;
  const auto *body = &p.getBody();
  if(p.isFromAssertion)
  {
    sva.assertion_item(*body, at);
    return;
  }
  if(p.procedureKind == ProceduralBlockKind::Final)
  {
    bool checks = false;
    if(!final_block(*body, checks))
      ctx.gap(at, "nontrivial final block");
    if(checks)
      ctx.recovery.omissions.emplace(at, "end-of-simulation check omitted");
    else
      ctx.recovery.widen(at, "final block");
    return;
  }
  if(display_process(p))
    return ctx.recovery.widen(at, "message-only process");
  const auto loc = location(ctx.sources, at);
  if(const auto latch = ctx.design.gates.latches.find(&p);
     latch != ctx.design.gates.latches.end())
  {
    procedure.process = &p;
    const ScopeGuard clear([&] { procedure.process = nullptr; });
    // Transparent in every frame, before the edge of the clock
    auto target = exprs.expression(latch->second->left(), true);
    auto value = exprs.assignment_rhs(*latch->second, target.type());
    auto &comb =
      current.items.module_items().emplace_back(ID_verilog_always_comb);
    comb.add_source_location() = loc;
    comb.add_to_operands(verilog_statementt{
      ID_verilog_blocking_assign, {std::move(target), std::move(value)}, loc});
    return;
  }
  const bool ff = p.procedureKind == ProceduralBlockKind::AlwaysFF;
  const bool legacy = p.procedureKind == ProceduralBlockKind::Always;
  const bool initial = p.procedureKind == ProceduralBlockKind::Initial;
  if(
    !ff && !legacy && !initial &&
    p.procedureKind != ProceduralBlockKind::AlwaysComb)
    ctx.gap(at, "procedure " + std::string(toString(p.procedureKind)));
  procedure.process = &p;
  const ScopeGuard clear_process([&] { procedure.process = nullptr; });
  if(auto it = ctx.design.timed_initials.find(&p);
     it != ctx.design.timed_initials.end())
  {
    if(ctx.semantics.multi_clock)
      ctx.gap(at, "initial cycle wait in --slang-multi-clock");
    if(ctx.semantics.four_state)
      ctx.gap(at, "timed initial with --four-state");
    return timed_initial(p, *it->second);
  }
  // Time has no relation to the clock here, so the state that the block
  // checks is unknown. Requiring every state is at least as strong.
  if(initial && delayed_checks(*body))
  {
    ctx.recovery.widen(at, "delayed initial assertion checked in every state");
    procedure.delayed_checks = true;
  }
  const ScopeGuard clear_delay([&] { procedure.delayed_checks = false; });
  verilog_module_itemt item{
    procedure.delayed_checks ? ID_verilog_always_comb
    : initial                ? ID_initial
    : ff                     ? ID_verilog_always_ff
    : legacy                 ? ID_verilog_always
                             : ID_verilog_always_comb};
  if(ff || legacy)
  {
    const auto *timed = body->as_if<TimedStatement>();
    if(!timed)
      ctx.gap(
        at,
        ff ? "always_ff without event control"
           : "always without event control");
    if(
      ctx.semantics.four_state && !ctx.semantics.multi_clock &&
      timed->timing.kind != TimingControlKind::ImplicitEvent &&
      !process_edge(timed->timing) && !async_reset(*timed))
      ctx.gap(at, "non-primary or asynchronous event with --four-state");
    if(legacy && current.names.in_checker() && !process_edge(timed->timing))
      ctx.timing_gap(at, "checker always without a single posedge");
    if(ctx.design.clocks)
      if(auto gated = ctx.design.clocks->gated_statement(*this, p, *timed))
      {
        item.operands().push_back(std::move(*gated));
        item.add_source_location() = location(ctx.sources, at);
        current.items.module_items().push_back(std::move(item));
        return;
      }
    exprt guard;
    const auto reset =
      ctx.semantics.multi_clock ? std::nullopt : async_reset(*timed);
    if(ctx.design.gated(reset ? *reset->edge : timed->timing))
    {
      // The clock has the value of its enable. The first reset also runs the
      // process while it is active, and stores the reset values again. The others
      // do so only when a reset becomes active: the first one may be released
      // while the clock is stopped, which is no event.
      const auto &edge =
        reset ? *reset->edge : timed->timing.as<SignalEventControl>();
      exprt enable = boolean(exprs.expression(edge.expr));
      if(reset)
        enable = or_exprt{
          std::move(enable),
          boolean(exprs.expression(*reset->tests[0]->conditions[0].expr))};
      if(auto it = ctx.reset_edges.find(&p); it != ctx.reset_edges.end())
      {
        const auto edge = ctx.symbols.lookup_ref(it->second).symbol_expr();
        reset_edge(edge, *timed, *reset->edge, loc);
        enable = or_exprt{std::move(enable), edge};
      }
      item.id(ID_verilog_always_ff);
      item.operands().push_back(verilog_statementt{
        ID_event_guard,
        {node(
           ID_verilog_event,
           bool_typet{},
           {node(ID_posedge, bool_typet{}, {true_exprt{}})}),
         verilog_statementt{
           ID_if, {std::move(enable), timed_body(*timed)}, loc}},
        loc});
      item.add_source_location() = loc;
      current.items.module_items().push_back(std::move(item));
      return;
    }
    const auto *reset_clock =
      reset ? ctx.design.canonical(reset->clock) : nullptr;
    if(ctx.semantics.multi_clock)
    {
      if(!ff && level_sensitive(timed->timing))
        guard = legacy_event(timed->timing);
      else
      {
        guard = explicit_event(*timed);
        current.process_event = &guard.operands().front();
      }
    }
    else if(reset_clock && current.reset_domain(ctx.design, reset_clock))
    {
      if(current.clock && !ctx.design.same_clock(current.clock, reset_clock))
        ctx.timing_gap(
          timed->timing.sourceRange.start(), "non-single-clock posedge");
      current.clock = reset_clock;
      guard = node(ID_verilog_event, bool_typet{}, {event_term(*reset->edge)});
    }
    else if(ff || reset)
    {
      current.posedge(ctx, timed->timing);
      current.clock = ctx.design.canonical(process_edge(timed->timing));
      auto edge = event_term(timed->timing);
      guard = node(ID_verilog_event, bool_typet{}, {std::move(edge)});
    }
    else
    {
      current.process_clock = ctx.design.canonical(process_edge(timed->timing));
      guard = legacy_event(timed->timing);
    }
    if(ff || reset)
    {
      item.id(ID_verilog_always_ff);
      current.process_clock = current.clock;
    }
    verilog_statementt event_guard{ID_event_guard};
    if(current.process_clock && process_edge(timed->timing))
      sva.guard_history(timed->stmt);
    auto body = timed_body(*timed);
    current.process_event = nullptr;
    event_guard.operands() = {std::move(guard), std::move(body)};
    sva.assertions.samples.frames.clear();
    sva.assertions.samples.shared = false;
    item.operands().push_back(std::move(event_guard));
    current.process_clock = nullptr;
  }
  else
    item.operands().push_back(statement(*body, true));
  item.add_source_location() = loc;
  current.items.module_items().push_back(std::move(item));
}
} // namespace slang_to_ebmc
