#include <slang/ast/ASTContext.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/ValuePath.h>
#include <slang/ast/symbols/SubroutineSymbols.h>
#include <slang/syntax/AllSyntax.h>

#include "slang_lowering.h"

namespace slang_to_ebmc
{
// EBMC retains the spelling of a returned literal on a constant parameter.
// Use slang's evaluation of preceding statements to determine reachability.
// The evaluated parameter value itself always comes from getValue().
void expr_lowerert::constant_call_spelling(
  const CallExpression &call,
  exprt &value) const
{
  if(call.isSystemCall())
    return;
  const auto &sub = *std::get<const SubroutineSymbol *>(call.subroutine);
  const auto &body = sub.getBody();
  const Statement *single = &body;
  const auto *list = body.as_if<StatementList>();
  const auto statements =
    list ? list->list : std::span<const Statement *const>{&single, 1};
  for(const auto *stmt : statements)
  {
    const auto *ret = stmt->as_if<ReturnStatement>();
    if(!ret)
      continue;
    if(
      !ret->expr || ret->expr->kind != ExpressionKind::IntegerLiteral ||
      !ret->expr->syntax || !sub.returnValVar)
      return;
    EvalContext eval(current.names.scope->asSymbol());
    std::vector<ConstantValue> args;
    for(const auto *actual : call.arguments())
      args.push_back(actual->eval(eval));
    if(
      args.size() != sub.getArguments().size() ||
      !eval.pushFrame(sub, call.sourceRange.start(), LookupLocation::max))
      ctx.gap(sub.location, "constant function arguments");
    for(size_t i = 0; i < args.size(); ++i)
      eval.createLocal(sub.getArguments()[i], std::move(args[i]));
    eval.createLocal(sub.returnValVar);
    for(const auto *prior : statements)
    {
      if(prior == stmt)
      {
        set_literal_spelling(value, spelling(*ret->expr));
        break;
      }
      if(prior->eval(eval) != Statement::EvalResult::Success)
        break;
    }
    eval.popFrame();
    return;
  }
}

// Native hierarchical_identifier appends the active named blocks to the
// full function or task identifier. The implicit return slot is the exception.
std::string statement_lowerert::frame_suffix(const SubroutineSymbol &sub) const
{
  return std::string(sub.name) + "." +
         current.names.prefix.substr(current.names.instance_prefix_length);
}

irep_idt statement_lowerert::local_lifetime(const VariableSymbol &var)
{
  const auto *syntax = var.getSyntax();
  const auto *data = syntax && syntax->parent
                       ? syntax->parent->as_if<syntax::DataDeclarationSyntax>()
                       : nullptr;
  if(data)
    for(const auto token : data->modifiers)
    {
      if(token.kind == parsing::TokenKind::AutomaticKeyword)
        return ID_automatic;
      if(token.kind == parsing::TokenKind::StaticKeyword)
        return ID_static;
    }
  return {};
}

// A dynamic dividend need not prevent proving an entry guard such as
// "if (divisor == 0) $fatal". Only bind known actuals, before any writes.
static const ConditionalStatement *
dead_diagnostic(const SubroutineSymbol &sub, const CallExpression &call)
{
  const auto *body = sub.getBody().as_if<StatementList>();
  if(!body)
    return nullptr;
  for(const auto *stmt : body->list)
  {
    if(const auto *decl = stmt->as_if<VariableDeclStatement>())
    {
      if(auto *init = decl->symbol.getInitializer();
         init && has_effect(*init, false))
        return nullptr;
      continue;
    }
    const auto *guard = stmt->as_if<ConditionalStatement>();
    if(
      !guard || guard->ifFalse || guard->conditions.size() != 1 ||
      guard->conditions.front().pattern ||
      guard->check != UniquePriorityCheck::None)
      return nullptr;
    const auto *block = guard->ifTrue.as_if<BlockStatement>();
    const auto *action =
      (block ? block->body : guard->ifTrue).as_if<ExpressionStatement>();
    const auto *task = action ? action->expr.as_if<CallExpression>() : nullptr;
    if(
      !task || !task->isSystemCall() ||
      (task->getSubroutineName() != "$fatal" &&
       task->getSubroutineName() != "$error"))
      return nullptr;
    const auto &test = *guard->conditions.front().expr;
    if(has_effect(test, false))
      return nullptr;
    EvalContext frame(sub);
    frame.pushEmptyFrame();
    for(size_t i = 0; i < call.arguments().size(); ++i)
    {
      const auto &arg = *call.arguments()[i];
      if(has_effect(arg, false))
        continue;
      EvalContext eval(sub);
      auto value = arg.eval(eval);
      if(
        value.isInteger() && !value.integer().hasUnknown() &&
        eval.getAllDiagnostics().empty())
        frame.createLocal(sub.getArguments()[i], std::move(value));
    }
    const auto result = test.eval(frame);
    return result.isFalse() && frame.getAllDiagnostics().empty() ? guard
                                                                 : nullptr;
  }
  return nullptr;
}

// Constant evaluation gives static locals fresh storage. That cannot stand
// in for a runtime call, including calls nested in the actual arguments.
static bool automatic_storage(const CallExpression &call, bool check_qualifiers)
{
  bool safe = true;
  std::set<const SubroutineSymbol *> seen;
  call.visit(makeVisitor(
    [&](auto &v, const CallExpression &nested)
    {
      if(!nested.isSystemCall())
      {
        const auto *sub = std::get<const SubroutineSymbol *>(nested.subroutine);
        if(sub->defaultLifetime != VariableLifetime::Automatic)
          safe = false;
        if(safe && seen.insert(sub).second)
          sub->visit(v);
      }
      v.visitDefault(nested);
    },
    [&](auto &, const VariableDeclStatement &decl)
    { safe &= decl.symbol.lifetime == VariableLifetime::Automatic; },
    [&](auto &v, const auto &stmt) requires requires
    { stmt.check == UniquePriorityCheck::None; } {
      // A folded call cannot emit its run-time qualifier checks.
      safe &= !check_qualifiers || stmt.check == UniquePriorityCheck::None;
      v.visitDefault(stmt);
    }));
  return safe;
}

void indexed_designt::index_live_calls(
  const InstanceSymbol &top,
  const lowering_contextt &ctx)
{
  top.visit(makeVisitor(
    [](auto &v, const GenerateBlockSymbol &block)
    {
      if(!block.isUninstantiated)
        v.visitDefault(block);
    },
    // Parameters are already evaluated. Follow subroutines only from
    // call sites, so an unused module wrapper cannot pull in a package.
    [](auto &, const ParameterSymbol &) {},
    [](auto &, const SubroutineSymbol &) {},
    [&](auto &, const NamedValueExpression &ref)
    {
      const auto &s = ref.symbol;
      if(
        (s.kind == SymbolKind::Variable || s.kind == SymbolKind::Net) &&
        s.getParentScope()->asSymbol().kind == SymbolKind::Package)
        ctx.gap(
          ref.sourceRange.start(), "package variable " + std::string(s.name));
    },
    [&](auto &v, const CallExpression &call)
    {
      if(!call.isSystemCall() && !call.thisClass())
      {
        const auto *sub = std::get<const SubroutineSymbol *>(call.subroutine);
        const bool package =
          sub->getParentScope()->asSymbol().kind == SymbolKind::Package;
        if(package)
        {
          EvalContext eval(top);
          auto value = call.eval(eval);
          if(
            value.isInteger() && eval.getAllDiagnostics().empty() &&
            automatic_storage(call, ctx.scratch.check_qualifiers))
          {
            folded_calls.emplace(&call, std::move(value));
            return;
          }
        }
        const auto [it, first] = live_calls.emplace(sub, nullptr);
        if(package && (first || it->second))
          it->second = dead_diagnostic(*sub, call);
        if(first)
          v.visitDefault(*sub);
      }
      v.visitDefault(call);
    }));
}

bool declaration_scratcht::pure_call(const CallExpression &call) const
{
  if(call.isSystemCall())
  {
    const auto function = system_function(call.getSubroutineName());
    return function == system_functiont::signedness_cast ||
           function == system_functiont::enum_method ||
           function == system_functiont::bit_vector;
  }
  return design.folded_calls.contains(&call) ||
         (!call.thisClass() &&
          pure_functions.contains(
            std::get<const SubroutineSymbol *>(call.subroutine)));
}

bool declaration_scratcht::index_calls(const SubroutineSymbol &sub)
{
  // An edge back to a subroutine still being visited closes a cycle.
  const auto [it, first] = reaches_recursion.emplace(&sub, true);
  if(!first)
    return it->second;
  bool recursive = false;
  // Package and interface functions may have static lifetime. The body
  // pass rejects reads before assignment and initialized static locals.
  const bool allow_static =
    sub.getParentScope()->asSymbol().kind == SymbolKind::Package ||
    interface_member(sub);
  // A field or slice is local only when the object it updates is local.
  bool pure =
    sub.returnValVar && !sub.hasOutputArgs() &&
    (allow_static || sub.defaultLifetime == VariableLifetime::Automatic);
  std::set<const Symbol *> locals{sub.returnValVar};
  for(const auto *arg : sub.getArguments())
    locals.insert(arg);
  EvalContext eval(sub);
  const auto local = [&](const Expression &lhs)
  {
    const auto owned = [&](const Expression &part)
    { return locals.contains(ValuePath(part, eval).rootSymbol()); };
    if(const auto *concat = lhs.as_if<ConcatenationExpression>())
      return std::ranges::all_of(
        concat->operands(),
        [&](const Expression *part) { return owned(*part); });
    return owned(lhs);
  };
  sub.getBody().visit(makeVisitor(
    [&](auto &visitor, const CallExpression &call)
    {
      if(design.folded_calls.contains(&call))
        return;
      if(!call.isSystemCall() && !call.thisClass())
        recursive |=
          index_calls(*std::get<const SubroutineSymbol *>(call.subroutine));
      pure &= pure_call(call) ||
              (omit_reports && call.isSystemCall() &&
               severity_task(call.getSubroutineName()));
      visitor.visitDefault(call);
    },
    [&](auto &visitor, const ConditionalStatement &branch)
    {
      const auto it = design.live_calls.find(&sub);
      if(it == design.live_calls.end() || it->second != &branch)
        visitor.visitDefault(branch);
    },
    [&](auto &visitor, const ForLoopStatement &loop)
    {
      locals.insert(loop.loopVars.begin(), loop.loopVars.end());
      visitor.visitDefault(loop);
    },
    [&](auto &visitor, const VariableDeclStatement &decl)
    {
      pure &=
        allow_static || decl.symbol.lifetime == VariableLifetime::Automatic;
      locals.insert(&decl.symbol);
      if(const auto *init = decl.symbol.getInitializer())
        init->visit(visitor);
    },
    [&](auto &visitor, const AssignmentExpression &a)
    {
      pure &= a.isBlocking() && !a.timingControl && local(a.left());
      visitor.visitDefault(a);
    },
    [&](auto &visitor, const UnaryExpression &op)
    {
      if(OpInfo::isLValue(op.op))
        pure &= local(op.operand());
      visitor.visitDefault(op);
    },
    [&](auto &visitor, const ReturnStatement &stmt)
    {
      if(stmt.expr)
        value_returns.insert(&sub);
      visitor.visitDefault(stmt);
    }));
  if(pure && !recursive)
    pure_functions.insert(&sub);
  it->second = recursive;
  return recursive;
}

void statement_lowerert::check_recursion(const SubroutineSymbol &sub) const
{
  // The RTL builder substitutes even the unselected operands of an
  // expression. Require a statement-level base case and no fallthrough.
  const auto *branch = sub.getBody().as_if<ConditionalStatement>();
  if(!branch || !branch->ifFalse || !sub.returnValVar)
    ctx.gap(sub.location, "recursive call chain with early return");
  const auto terminal = [&](const Statement &arm)
  {
    if(const auto *ret = arm.as_if<ReturnStatement>())
      return ret->expr != nullptr;
    const auto *stmt = arm.as_if<ExpressionStatement>();
    const auto *assign =
      stmt ? stmt->expr.as_if<AssignmentExpression>() : nullptr;
    const auto *lhs =
      assign ? assign->left().as_if<NamedValueExpression>() : nullptr;
    return lhs && &lhs->symbol == sub.returnValVar &&
           !assign->isNonBlocking() && !assign->op;
  };
  if(!terminal(branch->ifTrue) || !terminal(*branch->ifFalse))
    ctx.gap(sub.location, "recursive call chain with early return");
  sub.getBody().visit(makeVisitor(
    [&](auto &, const ConditionalExpression &expr)
    { ctx.gap(expr.sourceRange.start(), "recursive conditional expression"); },
    [&](auto &visitor, const BinaryExpression &expr)
    {
      if(OpInfo::isShortCircuit(expr.op))
        ctx.gap(expr.sourceRange.start(), "recursive short-circuit expression");
      visitor.visitDefault(expr);
    }));
}

void statement_lowerert::check_subroutine_exit(SourceLocation at) const
{
  const auto &sub = *procedure.subroutine;
  if(sub.returnValVar && procedure.unwritten_locals.count(sub.returnValVar))
    ctx.gap(at, "unassigned function result");
  for(const auto *arg : sub.getArguments())
    if(
      arg->direction == ArgumentDirection::Out &&
      procedure.unwritten_locals.count(arg))
      ctx.gap(at, "unassigned output argument");
}

static bool has_references(const SubroutineSymbol &sub)
{
  for(const auto *arg : sub.getArguments())
    if(arg->direction == ArgumentDirection::Ref)
      return true;
  return false;
}

// Copy-in/copy-out implements ref only when the callee cannot observe the
// actual through another name between entry and return (1800-2017 13.5.2).
static void
check_reference_body(const lowering_contextt &ctx, const SubroutineSymbol &sub)
{
  if(sub.defaultLifetime != VariableLifetime::Automatic)
    ctx.gap(sub.location, "reference in static subroutine");
  sub.getBody().visit(makeVisitor(
    [&](auto &, const NamedValueExpression &ref)
    {
      const auto *var = ref.symbol.as_if<VariableSymbol>();
      if(
        ref.symbol.kind != SymbolKind::Parameter &&
        ref.symbol.kind != SymbolKind::EnumValue &&
        (!var || var->lifetime != VariableLifetime::Automatic))
        ctx.gap(
          ref.sourceRange.start(), "nonlocal storage in reference subroutine");
    },
    [&](auto &, const HierarchicalValueExpression &ref)
    {
      ctx.gap(
        ref.sourceRange.start(), "hierarchical access in reference subroutine");
    },
    [&](auto &v, const CallExpression &call)
    {
      if(!call.isSystemCall() || !ctx.scratch.pure_call(call))
        ctx.gap(
          call.sourceRange.start(), "nested call in reference subroutine");
      v.visitDefault(call);
    },
    [&](auto &v, const AssignmentExpression &assign)
    {
      if(assign.isNonBlocking() || assign.timingControl)
        ctx.gap(assign.sourceRange.start(), "scheduled reference assignment");
      v.visitDefault(assign);
    }));
}

// Register signatures before lowering any body, including mutually visible
// functions. Each instance has its own slang symbols and native prefix.
void statement_lowerert::declare_subroutine(
  const SubroutineSymbol &sub,
  declaration_scratcht &builder)
{
  const auto *syntax = sub.getSyntax();
  const auto *decl =
    syntax ? syntax->as_if<syntax::FunctionDeclarationSyntax>() : nullptr;
  if(!decl || sub.thisVar || sub.name.empty())
    ctx.gap(sub.location, "subroutine declaration");
  const auto &proto = *decl->prototype;
  const bool task = sub.subroutineKind == SubroutineKind::Task;
  if(has_references(sub))
  {
    ctx.recovery.widen(sub.location, "reference parameter");
    check_reference_body(ctx, sub);
  }
  else if(task && proto.lifetime)
    ctx.gap(sub.location, "explicit task lifetime");
  if(builder.index_calls(sub))
    check_recursion(sub);

  typet result{ID_verilog_void};
  if(task)
    result = empty_typet{};
  else if(sub.returnValVar)
    result = types.type(sub.getReturnType(), sub.location, sub.returnValVar);

  const std::string name{sub.name};
  auto symbol =
    current.named_symbol(ctx, name, code_typet{{}, result}, sub.location);
  ctx.identifiers.emplace(&sub, symbol.name);
  ctx.add(std::move(symbol));
  auto &code =
    to_code_type(ctx.symbols.get_writeable_ref(ctx.identifiers.at(&sub)).type);
  sub.getBody().visit(makeVisitor(
    [&](auto &, const VariableDeclStatement &local)
    {
      if(local_lifetime(local.symbol) == ID_static)
        code.set("verilog_has_static_locals", true);
    }));
  if(proto.lifetime)
    code.set(
      ID_verilog_lifetime,
      sub.defaultLifetime == VariableLifetime::Automatic ? ID_automatic
                                                         : ID_static);

  // Native collects ANSI formals before the return slot and old-style
  // body declarations after it. This order fixes exported netlist IDs.
  auto &names = current.names;
  const auto length = names.prefix.size();
  const auto add_slot = [&]
  {
    if(!sub.returnValVar)
      return;
    names.prefix += name + ".";
    auto slot = current.named_symbol(ctx, name, result, sub.location);
    slot.is_lvalue = true;
    ctx.identifiers.emplace(sub.returnValVar, slot.name);
    ctx.add(std::move(slot));
    names.prefix.resize(length);
  };
  if(!proto.portList)
    add_slot();
  names.prefix += frame_suffix(sub);
  for(const auto *arg : sub.getArguments())
  {
    ctx.check_attributes(*arg);
    if(
      arg->flags.has(VariableFlags::RefStatic) || arg->getMergedVariable() ||
      (arg->direction != ArgumentDirection::In && arg->getDefaultValue()))
      ctx.gap(arg->location, "static reference, redeclared or default formal");
    auto formal = current.named_symbol(
      ctx,
      std::string(arg->name),
      types.type(arg->getType(), arg->location, arg),
      arg->location);
    formal.is_lvalue = true;
    formal.is_input = arg->direction != ArgumentDirection::Out;
    formal.is_output = arg->direction != ArgumentDirection::In &&
                       !arg->flags.has(VariableFlags::Const);
    auto &p = code.parameters().emplace_back(formal.type);
    p.set_base_name(formal.base_name);
    p.set_identifier(formal.name);
    p.set(ID_input, formal.is_input);
    p.set(ID_output, formal.is_output);
    ctx.identifiers.emplace(arg, formal.name);
    ctx.add(std::move(formal));
  }
  names.prefix.resize(length);
  if(proto.portList)
    add_slot();
}

// The type of a result or a formal. The resolved type replaces a written one
// with a bound, such as CFG.WIDTH, that has no spelling here.
typet statement_lowerert::written_type(
  const syntax::DataTypeSyntax *written,
  const ValueSymbol &symbol) const
{
  if(auto raw = types.declaration_type(written))
    return std::move(*raw);
  if(!ctx.semantics.four_state)
    ctx.recovery.widen(symbol.location, "resolved subroutine type");
  return types.type(symbol.getType(), symbol.location, &symbol);
}

void statement_lowerert::subroutine_item(const SubroutineSymbol &sub)
{
  const auto &syntax = sub.getSyntax()->as<syntax::FunctionDeclarationSyntax>();
  const auto &proto = *syntax.prototype;
  const bool task = sub.subroutineKind == SubroutineKind::Task;
  verilog_function_or_task_declt decl{task ? ID_task : ID_function};
  decl.add_source_location() = location(ctx.sources, sub.location);
  auto &names = current.names;
  const auto &identifier = ctx.identifiers.at(&sub);
  auto &d = decl.declarators().emplace_back();
  d.id(ID_verilog_identifier);
  d.set(ID_base_name, std::string(sub.name));
  d.set(ID_scope, names.lexical_prefix);
  d.identifier(identifier);
  if(!task)
  {
    auto &lifetime = decl.add(ID_verilog_lifetime);
    if(proto.lifetime)
      lifetime.id(
        sub.defaultLifetime == VariableLifetime::Automatic ? ID_automatic
                                                           : ID_static);
    if(!sub.returnValVar)
      decl.type() = typet{ID_verilog_void};
    else
      decl.type() = written_type(proto.returnType.get(), *sub.returnValVar);
  }

  const auto *outer = names.scope;
  const auto length = names.prefix.size();
  const auto lexical = names.lexical_prefix.size();
  names.prefix += frame_suffix(sub);
  names.lexical_prefix += std::string(sub.name) + ".";
  names.scope = &sub;
  procedure.subroutine = &sub;
  if(sub.returnValVar)
    procedure.unwritten_locals.insert(sub.returnValVar);
  const auto args = sub.getArguments();
  if(proto.portList && proto.portList->ports.size() != args.size())
    ctx.gap(sub.location, "subroutine port list");
  if(proto.portList)
    decl.ports();
  decl.declarations();
  for(size_t i = 0; i < args.size(); ++i)
  {
    const auto &arg = *args[i];
    if(arg.direction == ArgumentDirection::Out)
      procedure.unwritten_locals.insert(&arg);
    const auto *written = arg.getDeclaredType()->getTypeSyntax();
    bool implicit = false;
    if(proto.portList)
    {
      const auto *port =
        proto.portList->ports[i]->as_if<syntax::FunctionPortSyntax>();
      if(!port || port->varKeyword || !port->attributes.empty())
        ctx.gap(arg.location, "subroutine port syntax");
      written = port->dataType;
      implicit = !port->direction;
    }
    verilog_declt port;
    port.set_class(
      implicit                                  ? ID_verilog_no_direction
      : arg.direction == ArgumentDirection::In  ? ID_input
      : arg.direction == ArgumentDirection::Ref ? ID_verilog_ref
      : arg.direction == ArgumentDirection::Out ? ID_output
                                                : ID_inout);
    if(!written)
      port.type() = typet{ID_nil};
    else
      port.type() = written_type(written, arg);
    auto &formal = port.declarators().emplace_back();
    formal.id(ID_declarator);
    const auto *previous = outer->find(arg.name);
    const bool shadow =
      previous &&
      ctx.sources.isBeforeInCompilationUnit(previous->location, arg.location)
        .value_or(false);
    formal.set(
      ID_scope,
      shadow ? names.lexical_prefix.substr(0, lexical) + std::string(arg.name)
             : names.lexical_prefix);
    formal.set(ID_base_name, std::string(arg.name));
    if(proto.portList)
      decl.ports().push_back(std::move(port));
    else
    {
      const auto &s = ctx.symbols.lookup_ref(ctx.identifiers.at(&arg));
      formal.identifier(s.name);
      formal.type() = s.type;
      decl.declarations().push_back(std::move(port));
    }
  }

  for(const auto &member : sub.members())
  {
    ctx.check_attributes(member);
    if(
      &member == sub.returnValVar ||
      member.kind == SymbolKind::FormalArgument ||
      member.kind == SymbolKind::StatementBlock)
      continue;
    if(member.kind != SymbolKind::Variable)
      ctx.gap(
        member.location,
        "subroutine member " + std::string(toString(member.kind)));
  }

  auto &body = decl.body();
  std::map<const ValueSymbol *, bit_rangest> written;
  const auto emit = [&](const Statement &stmt)
  {
    if(const auto *local = stmt.as_if<VariableDeclStatement>())
    {
      auto item = local_variable(local->symbol, false);
      decl.declarations().push_back(to_verilog_decl(item));
      return;
    }
    body.statements().push_back(statement(stmt));

    // Unconditional stores at function scope can initialize a local one
    // field or slice at a time. Never count a dynamic or conditional store.
    const auto *expr = stmt.as_if<ExpressionStatement>();
    const auto *a = expr ? expr->expr.as_if<AssignmentExpression>() : nullptr;
    if(
      !a || !a->isBlocking() || a->op ||
      a->left().kind == ExpressionKind::NamedValue)
      return;
    EvalContext eval(sub);
    const ValuePath path(a->left(), eval);
    const auto *root = path.rootSymbol();
    if(
      root && path.isFullyStatic() && procedure.unwritten_locals.contains(root))
    {
      auto &ranges = written[root];
      ranges.insert(path.lspBounds);
      if(covers(ranges, 0, root->getType().getSelectableWidth() - 1))
        procedure.unwritten_locals.erase(root);
    }
  };
  const auto &bound = sub.getBody();
  if(const auto *list = bound.as_if<StatementList>())
  {
    for(const auto *stmt : list->list)
      emit(*stmt);
  }
  else
    emit(bound);
  check_subroutine_exit(sub.location);
  auto &value = ctx.symbols.get_writeable_ref(identifier).value;
  value = body;
  value.add(ID_verilog_declarations) = decl.find(ID_verilog_declarations);
  current.items.module_items().push_back(std::move(decl));
  procedure.unwritten_locals.clear();
  names.prefix.resize(length);
  names.lexical_prefix.resize(lexical);
  names.scope = outer;
  procedure.subroutine = nullptr;
  current.last_declaration = nullptr;
}

verilog_function_callt
expr_lowerert::call(const CallExpression &expr, bool as_statement) const
{
  const auto at = expr.sourceRange.start();
  if(expr.isSystemCall() || expr.thisClass())
    ctx.gap(at, "system or method call");
  const auto *sub = std::get<const SubroutineSymbol *>(expr.subroutine);
  const auto binding = ctx.identifiers.find(sub);
  if(binding == ctx.identifiers.end())
    ctx.gap(at, "unbound subroutine " + std::string(sub->name));
  if(
    const auto *syntax =
      expr.syntax ? expr.syntax->as_if<syntax::InvocationExpressionSyntax>()
                  : nullptr)
  {
    if(
      !syntax->attributes.empty() ||
      (syntax->left->kind != syntax::SyntaxKind::IdentifierName &&
       sub->getParentScope()->asSymbol().kind != SymbolKind::Package &&
       !(interface_member(*sub) && ctx.scratch.pure_call(expr))))
      ctx.gap(at, "qualified or attributed subroutine call");
    if(as_statement && syntax->arguments)
      for(const auto *arg : syntax->arguments->parameters)
        // Slang substitutes the bound formal default at each empty slot.
        if(
          arg->kind != syntax::SyntaxKind::OrderedArgument &&
          arg->kind != syntax::SyntaxKind::EmptyArgument)
          ctx.gap(at, "named statement argument");
  }
  // The native statement-call path has no return slot for an explicit
  // return expression. Assignment to the function name remains valid.
  if(as_statement && ctx.scratch.value_returns.count(sub))
    ctx.gap(at, "discarded function return expression");
  if(!procedure.subroutine && ctx.scratch.reaches_recursion.at(sub))
  {
    // Native expands calls in RTL. Admit recursion only when slang can
    // establish a finite result at this entry, retaining the original call.
    if(!sub->returnValVar || sub->hasOutputArgs())
      ctx.gap(at, "recursive task or output call");
    EvalContext eval(current.names.scope->asSymbol());
    const auto value = expr.eval(eval);
    if(!value.isInteger() || value.integer().hasUnknown())
      ctx.gap(at, "nonconstant recursion");
  }
  if(!as_statement && !sub->returnValVar)
    ctx.gap(at, "task or void function used as an expression");
  const auto &symbol = ctx.symbols.lookup_ref(binding->second);
  const auto &code = to_code_type(symbol.type);
  const auto args = expr.arguments();
  if(args.size() != code.parameters().size())
    ctx.gap(at, "argument count");
  verilog_function_callt result;
  result.function() = symbol.symbol_expr();
  if(!as_statement)
    result.type() = code.return_type();
  const bool references = has_references(*sub);
  std::map<const Symbol *, bool> actuals;
  for(size_t i = 0; i < args.size(); ++i)
  {
    const auto &formal = code.parameters()[i];
    const bool ref =
      sub->getArguments()[i]->direction == ArgumentDirection::Ref;
    const bool output = formal.get_bool(ID_output);
    if(ref || output)
    {
      // Slang wraps output actuals as assignments. Only the destination
      // belongs in the native argument list. RTL performs copy-back.
      const auto *assignment = args[i]->as_if<AssignmentExpression>();
      if(!ref && !assignment)
        ctx.gap(at, "output argument");
      const auto &actual = ref ? *args[i] : assignment->left();
      if(references)
      {
        const auto *name = actual.as_if<NamedValueExpression>();
        if(!name || !name->symbol.as_if<VariableSymbol>())
          ctx.gap(at, "reference requires a whole variable");
        const auto [it, first] = actuals.emplace(&name->symbol, output);
        if(!first && (output || it->second))
          ctx.gap(at, "aliased writable reference");
      }
      if(
        output && formal.get_bool(ID_input) &&
        ctx.reset_targets.contains(actual.getSymbolReference()))
        ctx.timing_gap(at, "inout argument writes async-reset variable");
      auto target = expression(actual, !formal.get_bool(ID_input));
      if(!same_layout(target.type(), formal.type()))
        ctx.gap(at, "output conversion");
      result.arguments().push_back(std::move(target));
    }
    else
    {
      if(references && has_effect(*args[i], false, &ctx.scratch))
        ctx.gap(at, "effectful argument in reference call");
      result.arguments().push_back(assignment_value(*args[i], formal.type()));
    }
  }
  result.add_source_location() = location(ctx.sources, at);
  return result;
}
} // namespace slang_to_ebmc
