#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/analysis/DataFlowAnalysis.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/ValuePath.h>
#include <slang/ast/symbols/AttributeSymbol.h>
#include <slang/ast/types/NetType.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <slang/util/ScopeGuard.h>
#include <verilog/aval_bval_encoding.h>
#include <verilog/convert_literals.h>
#include <verilog/verilog_bind.h>
#include <verilog/verilog_tristate.h>

#include "slang_clock.h"
#include "slang_lowering.h"
#include "slang_options.h"

#include <algorithm>

namespace slang_to_ebmc
{
symbolt module_contextt::named_symbol(
  const lowering_contextt &ctx,
  irep_idt base,
  const typet &t,
  SourceLocation at) const
{
  symbolt symbol{names.prefix + id2string(base), t, ID_Verilog};
  // Generate scopes and explicit genvars belong to the typed module.
  symbol.module = t.id() == ID_named_block || t.id() == ID_verilog_genvar
                    ? names.module
                    : ctx.root;
  symbol.base_name = base;
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.value = nil_exprt{};
  symbol.location = location(ctx.sources, at);
  // Undriven reports use the declaration's command-line file name.
  // Preserve source-manager names for includes and line directives.
  if(at)
  {
    const auto original = ctx.sources.getFullyOriginalLoc(at);
    const auto buffer = original.buffer();
    if(
      !ctx.sources.getIncludedFrom(buffer) &&
      ctx.sources.getFileName(original) == ctx.sources.getRawFileName(buffer))
      if(const auto it =
           ctx.design.input_paths.find(ctx.sources.getFullPath(buffer));
         it != ctx.design.input_paths.end())
        symbol.location.set_file(it->second);
  }
  return symbol;
}

void lowering_contextt::add(symbolt symbol)
{
  auto at = symbol.location;
  auto name = symbol.name;
  if(!symbols.insert(std::move(symbol)).second)
    throw ebmc_errort{}.with_exit_code(2).with_location(at)
      << "duplicate Verilog identifier " << name;
}

namespace
{
// Native acts only on these declaration attributes (anyconst and anyseq mark
// the declared symbols; allconst and allseq are rejected). It ignores every
// other attribute wherever it is written.
bool native_active(std::string_view name)
{
  return name == "anyconst" || name == "anyseq" || name == "allconst" ||
         name == "allseq";
}

// Synthesis placement and preservation hints have no behavioral effect.
bool cdc_attribute(std::string_view name)
{
  return name == "dont_touch" || name == "async_reg" || name == "no_ungroup" ||
         name == "no_boundary_optimization";
}

bool contains_aggregate_or_enum(const Type &t)
{
  const auto &c = t.getCanonicalType();
  if(c.isStruct() || c.isUnion() || c.isEnum())
    return true;
  if(const auto *packed = c.as_if<PackedArrayType>())
    return contains_aggregate_or_enum(packed->elementType);
  if(const auto *unpacked = c.as_if<FixedSizeUnpackedArrayType>())
    return contains_aggregate_or_enum(unpacked->elementType);
  return false;
}
} // namespace

void recovery_statet::widen(SourceLocation at, std::string what) const
{
  if(property_depth && !four_state)
    return;
  if(!first_widening)
    first_widening.emplace(at, what);
  widenings.emplace(at, std::move(what));
}

void lowering_contextt::check_attributes(const Symbol &s) const
{
  for(const auto *attribute : compilation.getAttributes(s))
    if(native_active(attribute->name))
      gap(s.location, "attributes on " + std::string(s.name));
    else if(
      (!semantics.multi_clock && !semantics.four_state) ||
      !cdc_attribute(attribute->name))
      recovery.widen(
        attribute->location, "attribute " + std::string(attribute->name));
}

void loweringt::mark_any(
  const ValueSymbol &s,
  symbolt &symbol,
  design_indext &builder)
{
  // Attributes native ignores are ignored; only the active ones are lowered.
  std::vector<const AttributeSymbol *> attributes;
  for(const auto *attribute : ctx.compilation.getAttributes(s))
    if(native_active(attribute->name))
      attributes.push_back(attribute);
    else if(
      (!ctx.semantics.multi_clock && !ctx.semantics.four_state) ||
      !cdc_attribute(attribute->name))
      ctx.recovery.widen(
        attribute->location, "attribute " + std::string(attribute->name));
  if(attributes.empty())
    return;
  const auto *parent = s.getSyntax() ? s.getSyntax()->parent.get() : nullptr;
  if(
    !parent || (parent->kind != syntax::SyntaxKind::NetDeclaration &&
                parent->kind != syntax::SyntaxKind::DataDeclaration))
    ctx.gap(s.location, "attributes outside a net or variable declaration");

  // Slang keeps only the last occurrence of a duplicate attribute.
  // Never infer a policy from a list that lost a declaration.
  std::size_t count = 0;
  for(const auto *group : parent->as<syntax::MemberSyntax>().attributes)
    for(const auto *spec : group->specs)
      count += native_active(spec->name.valueText());
  if(count != attributes.size())
    ctx.gap(s.location, "duplicate declaration attributes");

  auto &raw =
    builder.declaration_attributes.emplace(symbol.name, ID_verilog_attributes)
      .first->second;
  irep_idt any;
  for(const auto *attribute : attributes)
  {
    const auto name = std::string(attribute->name);
    const auto at = attribute->location;
    if(name == "allconst" || name == "allseq")
      ctx.gap(at, "universal attribute " + name);
    const auto *source = attribute->getSyntax();
    const auto *spec =
      source ? source->as_if<syntax::AttributeSpecSyntax>() : nullptr;
    if(!spec)
      ctx.gap(at, "declaration attribute without syntax");

    irept item{ID_verilog_attribute};
    auto &id = item.add(ID_name);
    id.id(ID_verilog_identifier);
    id.set(ID_base_name, name);
    id.set(ID_scope, current.names.lexical_prefix);
    if(spec->value)
    {
      const auto *expr = spec->value->expr.get();
      while(const auto *parens =
              expr->as_if<syntax::ParenthesizedExpressionSyntax>())
        expr = parens->expression.get();
      if(
        expr->kind != syntax::SyntaxKind::IntegerLiteralExpression &&
        expr->kind != syntax::SyntaxKind::IntegerVectorExpression)
        ctx.gap(at, "nonliteral " + name + " value");
      auto &value = item.add(ID_value);
      value.id(ID_constant);
      value.set(
        ID_value,
        syntax::SyntaxPrinter{}.setIncludeTrivia(false).print(*expr).str());
    }
    raw.move_to_sub(item);
    const auto &value = attribute->getValue();
    if(
      !value.isInteger() || value.integer().hasUnknown() ||
      (value.integer().isSigned() && value.integer().isNegative()) ||
      value.integer().getActiveBits() > 1)
      ctx.gap(at, "attribute value other than 0 or 1");
    if(value.integer().getActiveBits() && any != "anyseq")
      any = name;
  }
  if(!any.empty())
    set_formal_choice(symbol.type, any);
}

bool loweringt::plain_nonansi_output(std::string_view name) const
{
  if(!current.names.module_source)
    return false;
  for(const auto *member : current.names.module_source->members)
    if(const auto *port = member->as_if<syntax::PortDeclarationSyntax>())
      for(const auto *declarator : port->declarators)
        if(declarator->name.valueText() == name)
        {
          const auto *header =
            port->header->as_if<syntax::VariablePortHeaderSyntax>();
          const auto *type =
            header ? header->dataType->as_if<syntax::ImplicitTypeSyntax>()
                   : nullptr;
          return header && !header->varKeyword && type && !type->signing &&
                 type->dimensions.empty() && declarator->dimensions.empty();
        }
  return false;
}

// The kind of a net, and its use as a port.
void loweringt::set_net_type(
  const NetSymbol &net,
  const PortSymbol *port,
  symbolt &result)
{
  const auto at = net.location;
  auto [drive0, drive1] = net.getDriveStrength();
  if(net.getDelay() || net.getChargeStrength() || drive0 || drive1)
    ctx.gap(at, "delayed or strength-qualified net");
  if(ctx.semantics.four_state && net.netType.netKind == NetType::TriReg)
    ctx.gap(at, "trireg with --four-state");
  if(ctx.semantics.four_state && net.netType.netKind == NetType::Wire)
    set_net_kind(result.type, ID_wire);
  else if(net.netType.netKind != NetType::Wire)
  {
    static const std::map<NetType::NetKind, irep_idt> kinds = {
      {NetType::Supply0, ID_supply0},
      {NetType::Supply1, ID_supply1},
      {NetType::WAnd, ID_wand},
      {NetType::WOr, ID_wor},
      {NetType::TriAnd, ID_triand},
      {NetType::TriOr, ID_trior},
      {NetType::Tri, ID_tri},
      {NetType::Tri0, ID_tri0},
      {NetType::Tri1, ID_tri1},
      {NetType::TriReg, ID_trireg},
      {NetType::UWire, ID_uwire}};
    const auto kind = kinds.find(net.netType.netKind);
    if(
      kind == kinds.end() ||
      !is_tristate_net_type(result.type) ||
      (!ctx.semantics.four_state && is_four_valued(result.type)) ||
      aggregate(result.type))
      ctx.gap(at, "net " + std::string(net.name));
    const auto id = kind->second;
    // A pull port can collapse into its actual. Retain both sides of
    // that connection during RTL resolution, including reverse drivers.
    const bool pull = id == ID_tri0 || id == ID_tri1;
    if(port && pull && cone && cone->live.contains(&net))
      ctx.gap(at, "collapsed pull port in a partial design");
    const bool supported_output = id == ID_supply0 || id == ID_supply1 ||
                                  id == ID_wand || id == ID_wor ||
                                  id == ID_triand || id == ID_trior;
    if(
      port && !ctx.semantics.four_state &&
      !(id == ID_tri && port->direction == ArgumentDirection::InOut) &&
      (!(supported_output || pull) || port->direction != ArgumentDirection::Out))
      ctx.gap(at, "net port " + std::string(net.name));
    if(supported_output && !ctx.semantics.four_state)
      ctx.recovery.widen(at, "wired or supply net");
    set_net_kind(result.type, kind->second);
  }
}

void loweringt::declare_port(
  const ValueSymbol &s,
  const PortSymbol &port,
  symbolt &result,
  module_typet::portst &ports) const
{
  const auto at = s.location;
  const auto *net = s.as_if<NetSymbol>();
  const bool inout = port.direction == ArgumentDirection::InOut;
  if(
    inout && (!net || !port.isAnsiPort || aggregate(result.type) ||
              !s.getType().isIntegral() || s.getType().isEnum()))
    ctx.gap(at, "nonintegral or non-ANSI inout port");
  if(
    port.name != s.name || (port.direction != ArgumentDirection::In &&
                            port.direction != ArgumentDirection::Out && !inout))
    ctx.gap(at, "port " + std::string(port.name));
  if(port.getInitializer())
    ctx.gap(at, "port declaration initializer");
  // A separate scalar reg declaration supplies the driver and optional
  // initializer. Its output declaration already established the type.
  if(
    !port.isAnsiPort && port.direction == ArgumentDirection::Out &&
    result.type.id() == ID_bool &&
    result.type.get(ID_C_verilog_vector_type) == ID_reg &&
    plain_nonansi_output(port.name))
    result.type.remove(ID_C_verilog_vector_type);
  else if(!port.isAnsiPort && s.getInitializer())
    ctx.gap(at, "initializer on a port redeclaration");
  result.is_input = inout || port.direction == ArgumentDirection::In;
  result.is_output = inout || port.direction == ArgumentDirection::Out;
  result.is_lvalue &= result.is_output;
  ports.emplace_back(
    result.name,
    result.base_name,
    result.type,
    inout             ? ID_inout
    : result.is_input ? ID_input
                      : ID_output);
}

// The value of a parameter, with the literal spelling that native keeps.
void loweringt::set_parameter_value(const ParameterSymbol &p, symbolt &result)
  const
{
  const auto at = p.location;
  const auto &value = p.getValue();
  result.is_macro = true;
  if(value.isReal())
  {
    ieee_float_valuet number;
    number.from_double(value.real());
    result.value = number.to_expr();
    result.value.type() = result.type;
    return;
  }
  const auto *init = p.getInitializer();
  if(exprs.x_parameter(p))
  {
    // Each read of the parameter spells out its value instead.
    ctx.recovery.widen(at, "parameter with X bits");
    result.value = exprs.x_constant(value.integer(), result.type, at);
    return;
  }
  result.value = exprs.constant(value, result.type, at, init);
  while(init && init->kind == ExpressionKind::Conversion)
  {
    const auto &conversion = init->as<ConversionExpression>();
    if(conversion.conversionKind == ConversionKind::Explicit)
      break;
    init = &conversion.operand();
  }
  const auto *written = p.getDeclaredType()->getTypeSyntax();
  const auto *implicit =
    written ? written->as_if<syntax::ImplicitTypeSyntax>() : nullptr;
  const bool untyped = !written || (implicit && implicit->dimensions.empty() &&
                                    !implicit->signing);
  // Native keeps the literal spelling only when the parameter's target type
  // matches the literal's type and is not converted through a declared
  // four-state non-enum type (which parameter_type_and_value rebuilds).
  const bool keep_spelling =
    untyped || !p.getType().isFourState() ||
    result.type.get(ID_C_verilog_type) == ID_verilog_enum;
  auto set_spelling = [&](const irep_idt &text)
  {
    if(
      keep_spelling && !text.empty() &&
      convert_integral_literal(id2string(text)).type() == result.type)
      set_literal_spelling(result.value, text);
  };
  if(init && init->kind == ExpressionKind::IntegerLiteral && init->syntax)
    set_spelling(exprs.spelling(*init));
  else if(init && init->kind == ExpressionKind::Call)
  {
    exprs.constant_call_spelling(init->as<CallExpression>(), result.value);
    const auto text = literal_spelling(result.value);
    if(
      !text.empty() &&
      (!keep_spelling ||
       convert_integral_literal(id2string(text)).type() != result.type))
      clear_literal_spelling(result.value);
  }
  else if(init && init->as_if<ValueExpressionBase>())
  {
    const auto *parameter = &init->as<ValueExpressionBase>().symbol;
    const auto *source = parameter->as_if<ParameterSymbol>();
    if(source && source->isFromGenvar() && untyped)
    {
      result.type.set(ID_C_verilog_type, ID_integer);
      result.value.type() = result.type;
    }
    if(const auto found = ctx.identifiers.find(parameter);
       found != ctx.identifiers.end())
    {
      const auto &original = ctx.symbols.lookup_ref(found->second);
      if(original.is_macro)
        set_spelling(literal_spelling(original.value));
    }
  }
}

// A cast of a single UDP output is true only on rows driving one.
// Give that predicate a wire so a read before the instance works too.
void loweringt::declare_udp_one(const ValueSymbol &s, const symbolt &result)
{
  const auto drivers = analysis_manager->getDrivers(s);
  const auto *gate =
    drivers.size() == 1
      ? drivers[0]->containingSymbol->as_if<PrimitiveInstanceSymbol>()
      : nullptr;
  if(gate && gate->primitiveType.primitiveKind == PrimitiveSymbol::UserDefined)
  {
    auto one = current.named_symbol(
      ctx, std::string(s.name) + "::udp_one", bool_typet{}, s.location);
    ctx.udp_ones.emplace(result.name, one.symbol_expr());
    ctx.add(std::move(one));
  }
}

void loweringt::declare(
  const ValueSymbol &s,
  const PortSymbol *port,
  declaration_passt &declarations)
{
  const auto at = s.location;
  const auto *net = s.as_if<NetSymbol>();
  auto result = current.named_symbol(
    ctx, std::string(s.name), types.type(s.getType(), at, &s), at);
  if(!port && (net || s.kind == SymbolKind::Variable))
    mark_any(s, result, declarations.builder);
  else
    ctx.check_attributes(s);
  if(net)
    set_net_type(*net, port, result);
  if(net && net->isImplicit && !ctx.semantics.four_state)
    result.type = unsignedbv_typet{1};
  else if(
    net && !port && !aggregate(result.type) &&
    result.type.get(ID_C_verilog_vector_type).empty())
    result.type.set(ID_C_verilog_vector_type, ID_wire);
  result.is_lvalue =
    s.kind == SymbolKind::Variable || s.kind == SymbolKind::FormalArgument;
  if(const auto *var = s.as_if<VariableSymbol>();
     var && var->flags.has(VariableFlags::CheckerFreeVariable))
  {
    // A free checker variable can take a fresh value at every sample.
    if(
      s.getInitializer() || aggregate(result.type) ||
      !formal_choice(result.type).empty())
      ctx.gap(at, "initialized, aggregate or attributed checker free variable");
    set_formal_choice(result.type, "anyseq");
  }
  if(
    cone && (s.kind == SymbolKind::Variable || net) &&
    !cone->live.contains(&s) && !ctx.design.top_inputs.contains(&s))
  {
    // An unwritten variable gets next(v)=v in convert_initial_values.
    // A boxed driver must be able to choose a new value on every edge.
    result.is_lvalue = false;
    // Strip physical resolution and time-invariance before copying the
    // type into a port. Keep the value type and its entire layout intact.
    if(!net_kind(result.type).empty())
      set_net_kind(result.type, ID_wire);
    if(!formal_choice(result.type).empty())
      set_formal_choice(result.type, {});
    abstract_symbols->insert(result.name);
  }
  if(port)
    declare_port(s, *port, result, declarations.type.ports());
  if(ctx.semantics.four_state && !formal_choice(result.type).empty())
    ctx.gap(at, "formal choice with --four-state");
  if(const auto *p = s.as_if<ParameterSymbol>())
    set_parameter_value(*p, result);
  if(
    s.getType().isScalar() && s.getType().isFourState() &&
    (net || s.kind == SymbolKind::Variable))
    declare_udp_one(s, result);
  ctx.identifiers.emplace(&s, result.name);
  ctx.add(std::move(result));
}

void loweringt::declaration(
  const symbolt &symbol,
  const irep_idt &kind,
  const Expression *initializer,
  const syntax::SyntaxNode *parent,
  const syntax::DataTypeSyntax *written,
  bool redeclared,
  bool wire_port)
{
  verilog_declt decl;
  decl.set_class(kind);
  if(auto it = ctx.design.declaration_attributes.find(symbol.name);
     it != ctx.design.declaration_attributes.end())
    decl.add(ID_verilog_attributes) = it->second;
  verilog_declaratort declarator;
  declarator.id(ID_declarator);
  declarator.identifier(symbol.name);
  declarator.set(ID_base_name, symbol.base_name);
  declarator.type() = symbol.type;
  if(initializer)
    declarator.value() = exprs.assignment_value(*initializer, symbol.type);
  declarator.add_source_location() = symbol.location;
  if(auto raw = types.declaration_type(written, wire_port))
  {
    decl.type() = std::move(*raw);
    auto scope = current.names.lexical_prefix;
    if(redeclared)
      scope += id2string(symbol.base_name);
    declarator.set(ID_scope, scope);
  }
  if(parent && current.last_declaration == parent)
  {
    auto &previous = to_verilog_decl(current.items.module_items().back());
    previous.declarators().push_back(std::move(declarator));
    return;
  }
  current.last_declaration = parent;
  decl.declarators().push_back(std::move(declarator));
  current.items.module_items().push_back(std::move(decl));
}

// The array or vector with the given elements, in the order of their index.
// Unpacked arrays and concatenations start at the left bound, packed arrays
// at the lowest index.
static exprt join_elements(
  exprt::operandst elements,
  const ConstantRange &range,
  const typet &type)
{
  if(
    range.isDescending() &&
    type.get(ID_C_verilog_type) != ID_verilog_packed_array)
    std::reverse(elements.begin(), elements.end());
  if(type.id() == ID_array)
    return array_exprt{std::move(elements), to_verilog_array_type(type)};
  return concatenation_exprt{std::move(elements), type};
}

// Whether a loop variable of a process is read elsewhere, where the value
// that the reset arm leaves in it would be one cycle late.
static bool
read_elsewhere(const ValueSymbol &var, const ProceduralBlockSymbol &p)
{
  bool read = false;
  p.getParentScope()->getContainingInstance()->visit(makeVisitor(
    [&](auto &v, const ProceduralBlockSymbol &other)
    {
      if(&other != &p)
        v.visitDefault(other);
    },
    [&](auto &v, const ForLoopStatement &loop)
    {
      if(const auto [i, init] = loop_initializer(loop); i == &var && init)
        return init->visit(v);
      v.visitDefault(loop);
    },
    [&](auto &, const NamedValueExpression &e) { read |= &e.symbol == &var; },
    [&](auto &, const HierarchicalValueExpression &e)
    { read |= &e.symbol == &var; }));
  return read;
}

// The constants that the arms of an asynchronous reset store. Every arm
// must assign the same set of targets once.
struct loweringt::reset_collectort
{
  const loweringt &lowering;
  const ProceduralBlockSymbol &p;
  const design_indext &design;
  const async_resett &reset;

  const lowering_contextt &ctx = lowering.ctx;
  EvalContext eval{p};
  std::size_t arm = 0;
  std::map<
    std::pair<const ValueSymbol *, lowering_contextt::bit_boundst>,
    lowering_contextt::reset_targett>
    targets{};

  // The elements that a loop nest has stored so far, by their indices from
  // the outermost dimension
  using partst = std::map<std::vector<int32_t>, exprt>;
  std::size_t depth = 0;
  std::size_t steps = 0;
  std::map<const ValueSymbol *, partst> lanes{};

  [[noreturn]] void reject() const
  {
    ctx.timing_gap(p.location, "async-reset always_ff body not canonical");
  }
  bool constant_test(const Expression &);
  void statement(const Statement &);
  void loop(const ForLoopStatement &);
  void element(const AssignmentExpression &, const ConstantValue &);
  exprt image(
    const Type &,
    const typet &,
    std::size_t levels,
    partst::iterator &next,
    partst::iterator end) const;
  const Expression &whole_value(const Expression &) const;
  lowering_contextt::bit_boundst part(const Expression &);
  void assignment(const Statement &);
};

bool loweringt::reset_collectort::constant_test(const Expression &e)
{
  const auto test = e.eval(eval);
  if(
    !test.isInteger() || test.hasUnknown() || !eval.getAllDiagnostics().empty())
    reject();
  return test.isTrue();
}

void loweringt::reset_collectort::statement(const Statement &stmt)
{
  if(const auto *block = stmt.as_if<BlockStatement>())
  {
    if(block->blockKind != StatementBlockKind::Sequential)
      reject();
    return statement(block->body);
  }
  if(const auto *list = stmt.as_if<StatementList>())
  {
    if(list->list.empty())
      reject();
    if(list->list.size() == 2)
      if(const auto *loop = list->list.back()->as_if<ForLoopStatement>();
         loop && loop->loopVars.size() == 1)
        if(const auto *decl =
             list->list.front()->as_if<VariableDeclStatement>();
           decl && &decl->symbol == loop->loopVars.front())
          return this->loop(*loop);
    for(const auto *item : list->list)
      statement(*item);
    return;
  }
  if(const auto *branch = stmt.as_if<ConditionalStatement>())
  {
    if(
      branch->conditions.size() != 1 || branch->conditions.front().pattern ||
      branch->check != UniquePriorityCheck::None ||
      has_effect(*branch->conditions.front().expr, false))
      reject();
    if(constant_test(*branch->conditions.front().expr))
      statement(branch->ifTrue);
    else if(branch->ifFalse)
      statement(*branch->ifFalse);
    return;
  }
  if(const auto *loop = stmt.as_if<ForLoopStatement>())
    return this->loop(*loop);
  assignment(stmt);
}

// Build the asynchronous image only for a complete, injective set
// of constant packed stores. The clocked body still executes normally.
void loweringt::reset_collectort::loop(const ForLoopStatement &loop)
{
  const auto [var, init] = loop_initializer(loop);
  if(
    arm || reset.tests.size() != 1 || !init || !loop.stopExpr ||
    loop.steps.size() != 1 || has_effect(*loop.stopExpr, false) ||
    has_effect(*init, false) ||
    (loop.loopVars.empty() && read_elsewhere(*var, p)))
    reject();
  const auto *step = loop.steps.front();
  const auto *unary = step->as_if<UnaryExpression>();
  const auto *assign = step->as_if<AssignmentExpression>();
  const Expression *stepped =
    unary && OpInfo::isLValue(unary->op)            ? &unary->operand()
    : assign && !has_effect(assign->right(), false) ? &assign->left()
                                                    : nullptr;
  if(!stepped || stepped->getSymbolReference() != var)
    reject();
  if(!depth++)
  {
    eval.pushEmptyFrame();
    steps = 0;
  }
  auto start = init->eval(eval);
  if(!start.isInteger() || start.hasUnknown())
    reject();
  eval.createLocal(var, std::move(start));
  while(constant_test(*loop.stopExpr))
  {
    if(++steps > 65536)
      reject();
    statement(loop.body);
    if(!step->eval(eval))
      reject();
  }
  if(--depth)
    return;
  eval.popFrame();
  for(auto &[symbol, parts] : lanes)
  {
    auto &target = targets[{symbol, std::nullopt}];
    if(!target.branches.empty())
      reject();
    target.branches.emplace_back(reset.tests[arm]->conditions[0].expr, nullptr);
    auto next = parts.begin();
    target.packed_reset = image(
      symbol->getType(),
      ctx.symbols.lookup_ref(ctx.identifiers.at(symbol)).type,
      next->first.size(),
      next,
      parts.end());
    if(next != parts.end())
      reject();
  }
  lanes.clear();
}

// Join the elements of an array, which the loops must have stored completely.
exprt loweringt::reset_collectort::image(
  const Type &type,
  const typet &target,
  std::size_t levels,
  partst::iterator &next,
  partst::iterator end) const
{
  const auto range = type.getFixedRange();
  const auto &element = *type.getArrayElementType();
  exprt::operandst values;
  for(bitwidth_t i = 0; i < range.width(); ++i)
  {
    if(levels > 1)
    {
      values.push_back(image(
        element,
        lowering.types.type(element, p.location),
        levels - 1,
        next,
        end));
      continue;
    }
    if(next == end)
      reject();
    values.push_back(std::move(next++->second));
  }
  return join_elements(std::move(values), range, target);
}

// A store of one element in a loop. The selects of one variable must have
// the same depth, and their indices must be distinct.
void loweringt::reset_collectort::element(
  const AssignmentExpression &a,
  const ConstantValue &constant)
{
  std::vector<int32_t> path;
  const Expression *base = &a.left();
  for(; const auto *select = base->as_if<ElementSelectExpression>();
      base = &select->value())
  {
    const auto &array = *select->value().type;
    if(
      !(array.isPackedArray() ||
        (array.isUnpackedArray() && array.hasFixedRange())) ||
      has_effect(select->selector(), false))
      reject();
    const auto value = select->selector().eval(eval);
    const auto index = value.isInteger() && !value.hasUnknown()
                         ? value.integer().as<int32_t>()
                         : std::nullopt;
    if(
      !index || !array.getFixedRange().containsPoint(*index) ||
      !eval.getAllDiagnostics().empty())
      reject();
    path.insert(path.begin(), *index);
  }
  const auto &type = *a.left().type;
  if(
    path.empty() || !constant.isInteger() || has_effect(a.right(), false) ||
    (ctx.semantics.four_state && !type.isFourState()))
    reject();
  auto &parts = lanes[&base->as<NamedValueExpression>().symbol];
  if(!parts.empty() && parts.begin()->first.size() != path.size())
    reject();
  if(!parts
        .emplace(
          std::move(path),
          lowering.exprs.x_constant(
            constant.integer(),
            lowering.types.type(type, p.location),
            p.location))
        .second)
    reject();
}

// A part select that covers its operand, such as q[7:0] of logic [7:0] q
const Expression &
loweringt::reset_collectort::whole_value(const Expression &e) const
{
  const auto *select = e.as_if<RangeSelectExpression>();
  if(
    !select || select->getSelectionKind() != RangeSelectionKind::Simple ||
    !select->value().type->isIntegral())
    return e;
  const auto range = select->value().type->getFixedRange();
  const auto &exprs = lowering.exprs;
  return exprs.integer_constant(select->left()) == range.left &&
             exprs.integer_constant(select->right()) == range.right
           ? select->value()
           : e;
}

// Whether nested element and part selects with constant bounds name the bits
// of a variable
bool static_part(const ValuePath &path, const design_indext &design)
{
  if(!path.isFullyStatic() || has_effect(*path.fullExpr, false, &design))
    return false;
  for(const auto &select : path)
  {
    const auto *value = select.kind == ExpressionKind::ElementSelect
                          ? &select.as<ElementSelectExpression>().value()
                        : select.kind == ExpressionKind::RangeSelect
                          ? &select.as<RangeSelectExpression>().value()
                          : nullptr;
    if(
      select.kind == ExpressionKind::MemberAccess ||
      (value && !(value->type->isPackedArray() ||
                  (value->type->getCanonicalType().kind ==
                     SymbolKind::FixedSizeUnpackedArrayType &&
                   select.kind == ExpressionKind::ElementSelect))))
      return false;
  }
  return true;
}

lowering_contextt::bit_boundst
loweringt::reset_collectort::part(const Expression &e)
{
  const ValuePath path(e, eval);
  if(!static_part(path, design))
    reject();
  return path.lspBounds;
}

void loweringt::reset_collectort::assignment(const Statement &stmt)
{
  const auto *e = stmt.as_if<ExpressionStatement>();
  const auto *a = e ? e->expr.as_if<AssignmentExpression>() : nullptr;
  if(!a || !a->isNonBlocking() || a->timingControl)
    reject();
  const auto variable = [&](const Expression &expr) -> const ValueSymbol &
  {
    const auto *lhs = expr.as_if<NamedValueExpression>();
    if(
      !lhs || lhs->symbol.kind != SymbolKind::Variable ||
      lhs->symbol.getParentScope()->getContainingInstanceOrChecker() !=
        p.getParentScope()->getContainingInstance() ||
      !ctx.identifiers.contains(&lhs->symbol))
      reject();
    return lhs->symbol;
  };
  const auto constant = a->right().eval(eval);
  if(
    (!constant.isInteger() && !constant.isUnpacked()) ||
    !eval.getAllDiagnostics().empty())
    reject();
  const Expression *target = &a->left();
  if(const auto *concat = target->as_if<ConcatenationExpression>())
  {
    // Split a single reset image across whole registers, MSB first.
    if(
      depth || reset.tests.size() != 1 || !constant.isInteger() ||
      constant.hasUnknown() || has_effect(a->right(), false))
      reject();
    auto high = int32_t(constant.integer().getBitWidth());
    for(const auto *part : concat->operands())
    {
      const auto &symbol = variable(*part);
      auto &entry = targets[{&symbol, std::nullopt}];
      const auto width = int32_t(part->type->getBitWidth());
      if(!entry.branches.empty() || width <= 0 || width > high)
        reject();
      entry.branches.emplace_back(reset.tests[arm]->conditions[0].expr, nullptr);
      entry.packed_reset = lowering.exprs.constant(
        constant.integer().slice(high - 1, high - width),
        lowering.types.type(*part->type, p.location),
        p.location);
      high -= width;
    }
    if(high)
      reject();
    return;
  }
  if(!depth)
    target = &whole_value(*target);
  const Expression *select = target;
  while(target)
    if(const auto *inner = target->as_if<ElementSelectExpression>())
      target = &inner->value();
    else if(const auto *range = target->as_if<RangeSelectExpression>();
            range && !depth)
      target = &range->value();
    else
      break;
  const auto &symbol = variable(*target);
  if(depth)
    return element(*a, constant);
  lowering_contextt::bit_boundst bounds;
  if(select != target)
  {
    if(symbol.getInitializer())
      reject();
    bounds = part(*select);
  }
  auto &entry = targets[{&symbol, bounds}];
  if(entry.branches.size() != arm)
    reject();
  if(bounds)
    entry.select = select;
  entry.branches.emplace_back(
    reset.tests[arm]->conditions[0].expr, &a->right());
}

// The index of a target that is one element of its variable
static std::optional<int64_t> element_index(
  const lowering_contextt::reset_targett &target,
  const expr_lowerert &exprs)
{
  const auto *s =
    target.select ? target.select->as_if<ElementSelectExpression>() : nullptr;
  return s && s->value().kind == ExpressionKind::NamedValue
           ? exprs.integer_constant(s->selector())
           : std::nullopt;
}

// Collect the complete set before lowering any writer, including initial
// blocks and subroutines that precede the owning always_ff.
void loweringt::declare_reset(
  const ProceduralBlockSymbol &p,
  design_indext &design)
{
  const auto *timed = p.getBody().as_if<TimedStatement>();
  const auto reset = timed ? async_reset(*timed) : std::nullopt;
  if(!reset || (design.clocks && design.clocks->data_use(reset->edge->expr)))
    return; // The clock-gate contract handles its own reset targets.
  if(p.procedureKind == ProceduralBlockKind::Always && !reset->governed)
    return; // The clock audit rejects it.
  if(ctx.semantics.multi_clock)
  {
    // Event mode already tracks static packed slices. Split only banks
    // whose unpacked stores would otherwise claim the entire array.
    bool bank = false;
    reset->tests.front()->ifTrue.visit(makeVisitor(
      [&](auto &, const AssignmentExpression &a)
      {
        const auto *s = a.left().as_if<ElementSelectExpression>();
        bank |= s && s->value().type->isUnpackedArray();
      }));
    if(!bank)
      return;
  }
  const auto reject = [&]
  { ctx.timing_gap(p.location, "async-reset always_ff body not canonical"); };
  if(!reset->canonical)
    reject();
  std::set<const Symbol *> origins;
  if(auto clk = design.input_origins.find(reset->clock);
     clk != design.input_origins.end())
    origins.insert(clk->second);
  for(const auto *signal : reset->resets)
  {
    if(design.derived_resets.contains(signal))
      continue;
    auto origin = design.input_origins.find(signal);
    if(
      origin == design.input_origins.end() ||
      !design.top_inputs.count(origin->second) ||
      !origins.insert(origin->second).second)
      ctx.timing_gap(p.location, "non-single-clock posedge");
  }

  reset_collectort collector{*this, p, design, *reset};
  for(const auto *test : reset->tests)
  {
    collector.statement(test->ifTrue);
    ++collector.arm;
  }
  // A read after a blocking store would see the observable value, not the
  // stored one.
  std::set<const Expression *> targets;
  std::set<const Symbol *> stored, read;
  timed->stmt.visit(makeVisitor(
    [&](auto &v, const AssignmentExpression &a)
    {
      const ValuePath target(a.left(), collector.eval);
      targets.insert(target.rootExpr);
      if(!a.isNonBlocking())
        stored.insert(target.rootSymbol());
      if(a.op)
        read.insert(target.rootSymbol());
      v.visitDefault(a);
    },
    [&](auto &, const NamedValueExpression &e)
    {
      if(!targets.contains(&e))
        read.insert(&e.symbol);
    }));
  for(auto &[key, target] : collector.targets)
  {
    const auto &[symbol, bounds] = key;
    auto &elements = ctx.reset_targets[symbol];
    auto &q = ctx.symbols.get_writeable_ref(ctx.identifiers.at(symbol));
    if(
      target.branches.size() != collector.arm ||
      design.declaration_attributes.contains(q.name) ||
      (elements.empty() && !q.is_lvalue) ||
      (stored.contains(symbol) && read.contains(symbol)))
      reject();
    for(const auto &[other, _] : elements)
      if(
        !bounds || !other ||
        (bounds->first <= other->second && other->first <= bounds->second))
        reject();
    q.is_lvalue = false;
    target.owner = &p;
    add_reset_target(q, bounds, std::move(target), elements);
  }
}

// The register behind a variable, or behind the part that the target selects
void loweringt::add_reset_target(
  const symbolt &q,
  lowering_contextt::bit_boundst bounds,
  lowering_contextt::reset_targett target,
  lowering_contextt::reset_elementst &elements)
{
  auto name = "$async_reg$" + id2string(q.base_name);
  auto type = q.type;
  if(target.select)
  {
    const auto index = element_index(target, exprs);
    name += "$" + (index ? std::to_string(*index)
                         : std::to_string(bounds->first) + "_" +
                             std::to_string(bounds->second));
    type = exprs.expression(*target.select, true).type();
  }
  auto reg = current.named_symbol(ctx, name, type, target.owner->location);
  reg.is_lvalue = true;
  target.backing = reg.name;
  elements.emplace(bounds, std::move(target));
  ctx.add(std::move(reg));
}

// A process may store a part of a variable that has asynchronous resets
// for other parts only. The part gets a register of its own, without a reset.
// Any other store keeps its gap at the store itself.
void loweringt::declare_clocked_parts(
  const ProceduralBlockSymbol &p,
  const design_indext &design)
{
  const auto *timed = p.getBody().as_if<TimedStatement>();
  if(!timed || (!process_edge(timed->timing) && !async_reset(*timed)))
    return;
  EvalContext eval{p};
  // The parts that nonblocking assignments store. A read after any other
  // store would see the observable value, not the stored one.
  std::map<
    const ValueSymbol *,
    std::map<std::pair<uint64_t, uint64_t>, const Expression *>>
    stores;
  std::set<const ValueSymbol *> other;
  const auto store = [&](const Expression &target, bool nonblocking)
  {
    ValuePath::visitPaths(
      target,
      eval,
      [&](const ValuePath &path)
      {
        const auto *symbol = path.rootSymbol();
        const auto it =
          symbol ? ctx.reset_targets.find(symbol) : ctx.reset_targets.end();
        if(it == ctx.reset_targets.end() || it->second.contains(std::nullopt))
          return;
        if(!nonblocking)
          other.insert(symbol);
        else if(
          path.rootExpr->kind == ExpressionKind::NamedValue &&
          path.fullExpr != path.rootExpr && static_part(path, design))
          stores[symbol].emplace(path.lspBounds, path.fullExpr);
      },
      true);
  };
  timed->stmt.visit(makeVisitor(
    [&](auto &v, const AssignmentExpression &a)
    {
      store(a.left(), a.isNonBlocking() && !a.timingControl);
      v.visitDefault(a);
    },
    [&](auto &v, const UnaryExpression &u)
    {
      if(OpInfo::isLValue(u.op))
        store(u.operand(), false);
      v.visitDefault(u);
    },
    [&](auto &v, const CallExpression &call)
    {
      if(call.hasOutputArgs())
        for(const auto *argument : call.arguments())
          store(*argument, false);
      v.visitDefault(call);
    }));
  for(const auto &[symbol, parts] : stores)
  {
    if(
      other.contains(symbol) ||
      symbol->getParentScope()->getContainingInstanceOrChecker() !=
        p.getParentScope()->getContainingInstance())
      continue;
    auto &elements = ctx.reset_targets.at(symbol);
    const auto &q = ctx.symbols.lookup_ref(ctx.identifiers.at(symbol));
    for(const auto &[bounds, select] : parts)
    {
      const auto disjoint = [&](const auto &element)
      {
        return element.first->second < bounds.first ||
               bounds.second < element.first->first;
      };
      if(!std::all_of(elements.begin(), elements.end(), disjoint))
        continue;
      lowering_contextt::reset_targett target;
      target.owner = &p;
      target.select = select;
      add_reset_target(q, bounds, std::move(target), elements);
    }
  }
}

void loweringt::declare_latch(const ProceduralBlockSymbol &p)
{
  const bool legacy = p.procedureKind == ProceduralBlockKind::Always;
  const auto *body = &p.getBody();
  if(legacy)
  {
    const auto *timed = body->as_if<TimedStatement>();
    if(!timed || !level_sensitive(timed->timing) || current.names.in_checker())
      return;
    body = &timed->stmt;
  }

  // Retain whole objects, leaving all selects and loop control to the same
  // ordered statement lowering and bounded RTL unrolling as other processes.
  std::set<const ValueSymbol *> retained;
  analysis::AnalysisContext analysis(*analysis_manager);
  analysis::DefaultDFA flow(analysis, p, false);
  flow.run();
  if(flow.bad)
    ctx.gap(p.location, "incomplete latch analysis");
  flow.visitPartiallyAssigned(
    true,
    [&](const Symbol &symbol, const Expression &)
    { retained.insert(&symbol.as<ValueSymbol>()); });

  rtl.latch_targets(p, *body, retained);
  if(retained.empty())
  {
    if(!legacy)
      ctx.gap(p.location, "always_latch without assignments");
    return;
  }
  if(ctx.semantics.multi_clock)
    ctx.gap(p.location, "latch feedback in --slang-multi-clock");
  ctx.recovery.widen(p.location, legacy ? "inferred latch" : "always_latch");
  auto &targets = latches[&p];
  for(const auto *lhs : retained)
  {
    if(
      lhs->kind != SymbolKind::Variable || !ctx.identifiers.contains(lhs) ||
      lhs->getParentScope() != p.getParentScope())
      ctx.gap(p.location, "always_latch assignment target");
    const auto &q = ctx.symbols.lookup_ref(ctx.identifiers.at(lhs));
    if(
      !q.is_lvalue ||
      (q.type.id() == ID_union && !q.type.get_bool(ID_packed)) ||
      latch_storage.contains(lhs))
      ctx.gap(p.location, "aggregate or multiply driven latch");
    auto saved = current.named_symbol(
      ctx, id2string(q.base_name) + "$held", q.type, p.location);
    saved.is_lvalue = true;
    latch_storage.emplace(lhs, saved.name);
    targets.emplace(q.name, saved.name);
    ctx.add(std::move(saved));
  }
}

void loweringt::declaration_item(const ValueSymbol &s)
{
  const auto &symbol = ctx.symbols.lookup_ref(ctx.identifiers.at(&s));
  auto *initializer = s.getInitializer();
  if(auto it = latch_storage.find(&s); it != latch_storage.end())
  {
    declaration(
      ctx.symbols.lookup_ref(it->second),
      ID_reg,
      initializer,
      nullptr,
      nullptr);
    initializer = nullptr;
  }
  if(auto it = ctx.reset_targets.find(&s); it != ctx.reset_targets.end())
  {
    // The public symbol remains the read path for ports, SVA and injection.
    const auto &elements = it->second;
    const auto mux = [&](const lowering_contextt::reset_targett &target)
    {
      const auto &reg = ctx.symbols.lookup_ref(target.backing);
      declaration(reg, ID_reg, initializer, nullptr, nullptr);
      exprt value = reg.symbol_expr();
      if(ctx.semantics.multi_clock)
        return value; // The event engine applies the image and the edges.
      for(auto b = target.branches.rbegin(); b != target.branches.rend(); ++b)
        value = if_exprt{
          boolean(exprs.expression(*b->first), ctx.semantics.four_state),
          b->second ? exprs.assignment_value(*b->second, reg.type)
                    : *target.packed_reset,
          std::move(value)};
      return value;
    };
    const auto drive = [&](exprt target, exprt value)
    {
      verilog_module_itemt item{ID_continuous_assign};
      item.add_source_location() = symbol.location;
      item.operands().push_back(
        equal_exprt{std::move(target), std::move(value)});
      current.items.module_items().push_back(std::move(item));
    };
    // ValuePath bounds are disjoint and sorted from the least significant
    // bit, independent of the declared direction. Arrays need element order.
    const auto complete_vector = [&]
    {
      if(!s.getType().isSimpleBitVector())
        return false;
      uint64_t next = 0;
      for(const auto &[bounds, _] : elements)
      {
        if(bounds->first != next)
          return false;
        next = bounds->second + 1;
      }
      return next == s.getType().getBitWidth();
    };
    if(elements.contains(std::nullopt))
      drive(symbol.symbol_expr(), mux(elements.at(std::nullopt)));
    else if(complete_vector())
    {
      exprt::operandst parts;
      for(auto i = elements.rbegin(); i != elements.rend(); ++i)
        parts.push_back(mux(i->second));
      drive(
        symbol.symbol_expr(),
        concatenation_exprt{std::move(parts), symbol.type});
    }
    else
    {
      // All generated processes are indexed now.
      std::map<int64_t, const lowering_contextt::reset_targett *> lanes;
      for(const auto &[_, target] : elements)
        if(const auto index = element_index(target, exprs))
          lanes.emplace(*index, &target);
      const auto range = s.getType().getFixedRange();
      if(lanes.size() != range.width() || lanes.size() != elements.size())
      {
        // Continuous assignments drive the others, as in the first stage of
        // a pipeline.
        if(ctx.semantics.multi_clock || ctx.semantics.four_state)
          ctx.timing_gap(
            s.location, "async-reset always_ff body not canonical");
        ctx.recovery.widen(s.location, "async-reset elements of an array");
        for(const auto &[_, target] : elements)
          drive(exprs.expression(*target.select, true), mux(target));
      }
      else
      {
        exprt::operandst parts;
        for(const auto &[_, target] : lanes)
          parts.push_back(mux(*target));
        drive(
          symbol.symbol_expr(),
          join_elements(std::move(parts), range, symbol.type));
      }
    }
    initializer = nullptr;
  }
  const auto *net = s.as_if<NetSymbol>();
  if(!s.getSyntax() || (net && net->isImplicit && !ctx.semantics.four_state))
    return;

  const auto *parent = s.getSyntax()->parent.get();
  const bool port = symbol.is_input || symbol.is_output;
  const auto kind = net_kind(symbol.type);
  // A supply declaration also creates its constant driver, even on a port.
  if(kind == ID_supply0 || kind == ID_supply1)
    return declaration(
      symbol,
      kind,
      ctx.semantics.four_state ? initializer : nullptr,
      parent,
      nullptr);
  // Slang merges a non-ANSI port and its redeclaration into one symbol.
  // Emit the redeclaration here, in source order with its local siblings.
  if(
    port && (!parent || (parent->kind != syntax::SyntaxKind::DataDeclaration &&
                         parent->kind != syntax::SyntaxKind::NetDeclaration)))
    return;
  declaration(
    symbol,
    symbol.is_lvalue ? ID_reg
    : kind.empty()   ? ID_wire
                     : kind,
    initializer,
    parent,
    s.getDeclaredType()->getTypeSyntax(),
    port ||
      (current.names.scope->asSymbol().kind == SymbolKind::GenerateBlock &&
       ctx.design.redeclarations.count(s.getSyntax())));
}

// A parameter whose declaration has no native record, by name only. veval has
// to know which parameters an instance can override (1800-2017 6.20.1). The
// items also hold the localparams of generate blocks, by their bare names, so
// #localparam marks the ones of the module itself.
void loweringt::parameter_kind(std::string_view name, bool local)
{
  if(current.names.scope->asSymbol().kind != SymbolKind::InstanceBody)
    return;
  verilog_declaratort d;
  d.id(ID_parameter);
  d.type() = typet{ID_nil};
  d.set(ID_base_name, std::string(name));
  d.value().make_nil();
  verilog_module_itemt item{local ? ID_local_parameter_decl : ID_parameter_decl};
  item.type() = typet{local ? ID_nil : ID_type};
  if(local)
    item.set(ID_C_localparam, true);
  item.add_to_operands(std::move(d));
  current.items.module_items().push_back(std::move(item));
}

void loweringt::parameter_item(const ParameterSymbol &parameter)
{
  if(parameter.isFromGenvar())
    return;
  const auto record_local = [&]
  {
    if(parameter.isLocalParam())
      parameter_kind(parameter.name, true);
  };
  if(parameter.isPortParam())
    return record_local();
  const auto &type = *parameter.getDeclaredType();
  const auto *written = type.getTypeSyntax();
  const auto *init = type.getInitializerSyntax();
  if(!written || !init)
    return record_local();
  auto raw = types.declaration_type(written);
  auto value =
    parameter.isOverridden()
      ? std::optional<exprt>{ctx.symbols
                               .lookup_ref(ctx.identifiers.at(&parameter))
                               .value}
      : types.written_constant(*init);
  if(!value || !raw)
    return record_local();
  verilog_declaratort d;
  d.id(ID_parameter);
  d.type() = typet{ID_nil};
  d.set(ID_base_name, std::string(parameter.name));
  d.value() = std::move(*value);
  auto &items = current.items.module_items();
  if(current.last_declaration != written)
  {
    verilog_module_itemt item{
      parameter.isLocalParam() ? ID_local_parameter_decl : ID_parameter_decl};
    item.type() = std::move(*raw);
    if(
      parameter.isLocalParam() &&
      current.names.scope->asSymbol().kind == SymbolKind::InstanceBody)
      item.set(ID_C_localparam, true);
    items.push_back(std::move(item));
    current.last_declaration = written;
  }
  items.back().add_to_operands(std::move(d));
}

void loweringt::nonansi_port_declarations(
  const syntax::ModuleDeclarationSyntax &module)
{
  if(
    !module.header->ports ||
    module.header->ports->kind != syntax::SyntaxKind::NonAnsiPortList)
    return;

  for(const auto *member : module.members)
  {
    if(
      const auto *parameters =
        member->as_if<syntax::ParameterDeclarationStatementSyntax>())
    {
      const auto *values =
        parameters->parameter->as_if<syntax::ParameterDeclarationSyntax>();
      if(!values)
        continue;
      for(const auto *d : values->declarators)
      {
        const auto *s = current.names.scope->find(d->name.valueText());
        if(s && s->kind == SymbolKind::Parameter)
          parameter_item(s->as<ParameterSymbol>());
      }
      continue;
    }
    const auto *port = member->as_if<syntax::PortDeclarationSyntax>();
    if(!port)
      continue;
    const auto *net = port->header->as_if<syntax::NetPortHeaderSyntax>();
    const auto *var = port->header->as_if<syntax::VariablePortHeaderSyntax>();
    if(port->header->kind == syntax::SyntaxKind::InterfacePortHeader)
      continue;
    if(!net && !var)
      ctx.gap(port->sourceRange().start(), "non-ANSI port header");
    for(const auto *decl : port->declarators)
    {
      const auto *symbol = ctx.symbols.lookup(
        current.names.prefix + std::string(decl->name.valueText()));
      if(symbol && (symbol->is_input || symbol->is_output))
        declaration(
          *symbol,
          symbol->is_input ? ID_input : ID_output,
          nullptr,
          port,
          net ? net->dataType.get() : var->dataType.get(),
          false,
          net && net->netType.kind == parsing::TokenKind::WireKeyword);
    }
  }
}

// Slang leaves array element names empty and numbers each dimension
// from its lower bound, independent of the direction of its range.
static std::string instance_base_name(const InstanceSymbolBase &instance)
{
  if(instance.arrayPath.empty())
    return std::string(instance.name);
  std::string name{instance.getArrayName()};
  SmallVector<ConstantRange> ranges;
  instance.getArrayDimensions(ranges);
  for(size_t i = 0; i < ranges.size(); ++i)
  {
    const auto index = ranges[i].lower() + int64_t(instance.arrayPath[i]);
    name += "[" + std::to_string(index) + "]";
  }
  return name;
}

std::string loweringt::instance_name(const InstanceSymbol &instance) const
{
  return id2string(ctx.root) + "." + instance.getHierarchicalPath();
}

irep_idt loweringt::module_name(const InstanceSymbol &instance) const
{
  if(instance.isTopLevel())
    return verilog_module_symbol(std::string(instance.name));
  return instance_name(instance) + "$module";
}

void loweringt::select_module(const InstanceSymbol &instance)
{
  current = module_contextt{};
  procedure = procedure_statet{};
  assertions = assertion_statet{};
  auto &names = current.names;
  names.prefix = instance_name(instance) + ".";
  names.instance_prefix_length = names.prefix.size();
  names.module = module_name(instance);
  names.top = instance.isTopLevel();
  names.scope = &instance.body;
  names.lexical_prefix = std::string(instance.getDefinition().name) + ".";
  const auto *source = instance.getDefinition().getSyntax();
  names.module_source =
    source ? source->as_if<syntax::ModuleDeclarationSyntax>() : nullptr;
}

void loweringt::declare_modules(
  const InstanceSymbol &instance,
  std::vector<modulet> &modules,
  design_indext &builder)
{
  ctx.check_attributes(instance);
  ctx.check_attributes(instance.getDefinition());
  if(
    (!instance.isModule() && !instance.isInterface()) ||
    instance.getArrayName().empty())
    ctx.gap(instance.location, "module instance " + std::string(instance.name));
  // Slang inserts bound instances in the target scope with resolved
  // connections. Visit them once, just like explicit children (23.11).
  if(instance.body.flags.has(InstanceFlags::FromBind))
    ctx.recovery.widen(instance.location, "bind directive");
  if(instance.isInterface())
    ctx.recovery.widen(instance.location, "interface instance");
  select_module(instance);
  // A non-ANSI port expression can select only part of an internal
  // signal, even when the external and internal names are identical.
  if(current.names.module_source && current.names.module_source->header->ports)
    if(
      const auto *ports = current.names.module_source->header->ports
                            ->as_if<syntax::NonAnsiPortListSyntax>())
      for(const auto *port : ports->ports)
        if(const auto *explicit_port =
             port->as_if<syntax::ExplicitNonAnsiPortSyntax>();
           explicit_port &&
           (!explicit_port->expr ||
            explicit_port->expr->kind != syntax::SyntaxKind::PortConcatenation))
          ctx.gap(port->sourceRange().start(), "non-ANSI port expression");

  symbolt symbol{
    instance_name(instance), verilog_module_instance_typet{}, ID_Verilog};
  symbol.module = ctx.root;
  symbol.base_name = instance_base_name(instance);
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.value = verilog_module_instancet{module_name(instance)};
  ctx.add(std::move(symbol));

  declaration_passt declarations{builder, {}, {}, {}};
  // Register header type parameters before their uses. Keep aggregate
  // body typedefs in members(), after non-ANSI ports have been checked.
  for(const auto &s : instance.body.members())
  {
    if(const auto *p = s.as_if<TypeParameterSymbol>())
    {
      if(
        p->isPortParam() ||
        !contains_aggregate_or_enum(p->targetType.getType()))
        declare_type_parameter(*p, builder);
    }
    else if(const auto *alias = s.as_if<TypeAliasType>();
            alias && !contains_aggregate_or_enum(alias->targetType.getType()))
      declare_typedef(*alias);
  }
  // The native module type retains the port list even when it is empty.
  auto &ports = declarations.type.ports();
  ports.reserve(instance.body.getPortList().size());
  for(const auto *p : instance.body.getPortList())
  {
    // Interface ports are references to elaborated instances. Only value
    // ports have RTL connections and contribute to positional arity.
    if(const auto *iface = p->as_if<InterfacePortSymbol>())
    {
      if(!iface->getConnection().first)
        ctx.gap(p->location, "unconnected interface port");
      continue;
    }
    if(const auto *multi = p->as_if<MultiPortSymbol>())
    {
      // Slang expands the external connection into one bound expression
      // per part. Index them by identity, including repeated selections.
      for(const auto *part : multi->ports)
      {
        const bool input = part->direction == ArgumentDirection::In;
        if(
          !part->internalSymbol ||
          (!input && part->direction != ArgumentDirection::Out))
          ctx.gap(p->location, "bidirectional compound port");
        if(!part->getInternalExpr())
        {
          if(ctx.identifiers.contains(part->internalSymbol))
            ctx.gap(p->location, "duplicate compound port");
          declare(part->internalSymbol->as<ValueSymbol>(), part, declarations);
          continue;
        }
        auto formal = current.named_symbol(
          ctx,
          "$port" + std::to_string(ports.size()),
          types.type(part->getType(), p->location),
          p->location);
        formal.is_input = input;
        formal.is_output = !input;
        ports.emplace_back(
          formal.name,
          formal.base_name,
          formal.type,
          input ? ID_input : ID_output);
        ctx.identifiers.emplace(part, formal.name);
        ctx.add(std::move(formal));
      }
      continue;
    }
    const auto *port = p->as_if<PortSymbol>();
    if(port && port->getInternalExpr())
      ctx.gap(p->location, "port expression");
    if(
      !port || !port->internalSymbol ||
      !port->internalSymbol->getDeclaredType())
      ctx.gap(p->location, "port " + std::string(p->name));
    declare(port->internalSymbol->as<ValueSymbol>(), port, declarations);
    if(!cone)
      builder.index_port(
        instance, *port, ctx.identifiers.at(port->internalSymbol));
  }
  if(!builder.clocks || !builder.clocks->replaces(instance))
    members(instance.body, &declarations);
  // All asynchronous resets of the module are known now. Name each register
  // in the scope of its process.
  for(const auto &[p, prefix] : declarations.clocked)
  {
    const auto module = std::exchange(current.names.prefix, prefix);
    declare_clocked_parts(*p, builder);
    current.names.prefix = module;
  }
  // Native checks children in source order before registering the
  // enclosing module's properties. This order is visible in the results.
  for(const auto *child : declarations.children)
    declare_modules(*child, modules, builder);
  modules.emplace_back(&instance, std::move(declarations.type));
}

void loweringt::instance_parameters(
  const syntax::HierarchyInstantiationSyntax &syntax,
  const InstanceSymbol &instance,
  verilog_instt &inst)
{
  if(!syntax.parameters || syntax.parameters->parameters.empty())
  {
    inst.add(ID_parameter_assignments) = nil_exprt{};
    return;
  }

  // Both value and type arguments have already been resolved in the
  // instantiating scope. Keep that specialization, including mixed lists.
  auto formals = instance.body.getParameters();
  for(const auto *parameter : syntax.parameters->parameters)
  {
    const auto *named = parameter->as_if<syntax::NamedParamAssignmentSyntax>();
    const Symbol *formal = nullptr;
    if(named)
    {
      if(!named->expr)
        ctx.gap(named->name.location(), "empty parameter override");
      formal = instance.body.find(named->name.valueText());
    }
    else
    {
      while(!formals.empty() && formals.front()->isLocalParam())
        formals = formals.subspan(1);
      if(!formals.empty())
      {
        formal = &formals.front()->symbol;
        formals = formals.subspan(1);
      }
    }
    if(!formal || !ctx.identifiers.count(formal))
      ctx.gap(parameter->sourceRange().start(), "unbound parameter override");
    const auto &symbol = ctx.symbols.lookup_ref(ctx.identifiers.at(formal));
    exprt value = symbol.is_type ? exprt{ID_type, symbol.type} : symbol.value;
    if(named)
    {
      exprt assignment{ID_named_parameter_assignment};
      assignment.set(ID_parameter, std::string(named->name.valueText()));
      assignment.add(ID_value) = std::move(value);
      value = std::move(assignment);
    }
    inst.parameter_assignments().push_back(std::move(value));
  }
}

void loweringt::primitive_item(
  const PrimitiveInstanceSymbol &gate,
  std::map<const syntax::SyntaxNode *, std::size_t> &groups)
{
  const auto at = gate.location;
  const auto *syntax = gate.getSyntax();
  const auto *instance =
    syntax ? syntax->as_if<syntax::HierarchicalInstanceSyntax>() : nullptr;
  const irep_idt kind{std::string(gate.primitiveType.name)};
  const auto [drive0, drive1] = gate.getDriveStrength();
  const auto primitive = gate.primitiveType.primitiveKind;
  const bool udp = primitive == PrimitiveSymbol::UserDefined;
  const bool logic = udp || primitive == PrimitiveSymbol::NInput ||
                     primitive == PrimitiveSymbol::NOutput;
  const bool tristate = kind == ID_bufif0 || kind == ID_bufif1 ||
                        kind == ID_notif0 || kind == ID_notif1;
  if(ctx.semantics.four_state && !tristate)
    ctx.gap(at, "primitive " + id2string(kind) + " with --four-state");
  if(
    !gate.arrayPath.empty() &&
    (gate.arrayPath.size() != 1 ||
     (!logic && !(ctx.semantics.four_state && tristate)) || udp))
    ctx.gap(at, "unsupported primitive array");
  if(logic)
    ctx.recovery.widen(at, udp ? "user-defined primitive" : "logic gate");
  if(
    udp &&
    (gate.primitiveType.isSequential || gate.primitiveType.isEdgeSensitive))
    ctx.gap(at, "sequential or edge-sensitive UDP");
  if(!instance || !instance->parent || (!logic && !is_tristate_switch(kind)))
    ctx.gap(at, "primitive " + id2string(kind));
  if(drive0 || drive1 || gate.getDelay())
    ctx.gap(at, "delayed or strength-qualified primitive");
  for(const auto *connection : instance->connections)
    if(!connection->attributes.empty())
      ctx.gap(at, "primitive connection attributes");

  const auto anon = ctx.design.block_ids.find(instance);
  if(!instance->decl && anon == ctx.design.block_ids.end())
    ctx.gap(at, "unindexed primitive instance");
  const auto base = instance->decl ? instance_base_name(gate) : anon->second;

  verilog_inst_baset::instancet item;
  item.id(ID_inst);
  item.base_name(base);
  item.type() = bool_typet{};
  item.add_source_location() = location(ctx.sources, at);
  const auto ports = gate.getPortConnections();
  if(
    ports.size() < 2 ||
    ((udp || !logic) && ports.size() != gate.primitiveType.ports.size()))
    ctx.gap(at, "primitive terminal count");
  const auto outputs =
    primitive == PrimitiveSymbol::NOutput ? ports.size() - 1 : 1;
  for(const auto *port : ports)
  {
    const bool output = item.connections().size() < outputs;
    if(output)
      if(const auto *assignment = port->as_if<AssignmentExpression>())
        port = &assignment->left();
    const auto &terminal = port->unwrapImplicitConversions();
    if(terminal.type->getBitWidth() != 1)
      ctx.gap(at, "non-scalar primitive terminal");
    if(output)
    {
      const auto *ref = terminal.getSymbolReference();
      if(
        !ref || (ref->kind != SymbolKind::Net &&
                 !(logic && ref->kind == SymbolKind::Variable)))
        ctx.gap(at, "primitive output");
    }
    if(udp && !output && has_effect(terminal, false, &ctx.design))
      ctx.gap(at, "effectful UDP input");
    auto value = exprs.expression(terminal, output);
    if(
      aggregate(value.type()) ||
      value.type().get(ID_C_verilog_type) == ID_verilog_enum)
      ctx.gap(at, "aggregate or enum primitive terminal");
    if(logic && !output)
      value = boolean(std::move(value));
    item.connections().push_back(std::move(value));
  }
  auto &items = current.items.module_items();
  if(udp)
  {
    // Slang validates overlapping rows. Collect the two sets of matching
    // input patterns separately: a missing row yields X (1800-2017 29.3).
    exprt::operandst matches[2];
    auto &pins = item.connections();
    for(const auto &row : gate.primitiveType.table)
    {
      if(row.output != '0' && row.output != '1')
        ctx.gap(at, "nonbinary UDP output");
      exprt::operandst terms;
      for(size_t i = 0; i < row.inputs.size(); ++i)
      {
        const auto input = row.inputs[i];
        if(input == '?')
          continue;
        if(input != '0' && input != '1')
          ctx.gap(at, "unsupported UDP input pattern");
        terms.push_back(input == '1' ? pins[i + 1] : not_exprt{pins[i + 1]});
      }
      matches[row.output - '0'].push_back(conjunction(terms));
    }
    verilog_module_itemt assign{ID_continuous_assign};
    exprt value = disjunction(matches[1]);
    if(pins.front().id() == ID_symbol)
    {
      auto it = ctx.udp_ones.find(to_symbol_expr(pins.front()).identifier());
      if(it != ctx.udp_ones.end())
      {
        assign.add_to_operands(equal_exprt{it->second, value});
        value = it->second;
      }
    }
    if(ports.front()->type->isFourState())
      value = if_exprt{
        value,
        true_exprt{},
        if_exprt{
          disjunction(matches[0]),
          false_exprt{},
          nondet_symbol_exprt{
            current.names.prefix + id2string(base) + "::udp_x", bool_typet{}}}};
    assign.add_source_location() = location(ctx.sources, at);
    assign.add_to_operands(equal_exprt{
      pins.front(),
      typecast_exprt::conditional_cast(value, pins.front().type())});
    items.push_back(std::move(assign));
    return;
  }

  auto symbol =
    current.named_symbol(ctx, base, typet{ID_primitive_module_instance}, at);
  symbol.value = verilog_module_instancet{verilog_module_symbol(kind)};
  ctx.add(std::move(symbol));
  const auto [group, inserted] =
    groups.emplace(instance->parent.get(), items.size());
  if(inserted)
  {
    verilog_inst_builtint statement;
    statement.module_base_name(kind);
    statement.add_source_location() = location(ctx.sources, at);
    items.push_back(std::move(statement));
  }
  to_verilog_inst_builtin(items[group->second])
    .instances()
    .push_back(std::move(item));
}

// Net aliases and inout actuals collapse the same physical bits. Slang
// validates select direction and bounds against the declared range.
static exprt net_binding(const expr_lowerert &exprs, const Expression &ref)
{
  const auto at = ref.sourceRange.start();
  const auto *base = &ref;
  if(const auto *bit = ref.as_if<ElementSelectExpression>())
  {
    if(!exprs.integer_constant(bit->selector()))
      exprs.ctx.gap(at, "nonconstant net bit select");
    base = &bit->value();
  }
  else if(const auto *part = ref.as_if<RangeSelectExpression>())
  {
    if(!exprs.integer_constant(part->left()))
      exprs.ctx.gap(at, "nonconstant net part select");
    base = &part->value();
  }
  const auto *name = base->as_if<NamedValueExpression>();
  const auto *net = name ? name->symbol.as_if<NetSymbol>() : nullptr;
  if(
    !net ||
    (!exprs.ctx.semantics.four_state && net->netType.netKind != NetType::Wire &&
     net->netType.netKind != NetType::Tri) ||
    !base->type->isIntegral() || base->type->isEnum())
    exprs.ctx.gap(at, "binding other than a wire or tri net or slice");
  auto value = exprs.expression(ref, true);
  const auto &root = base == &ref ? value : value.operands().front();
  if(
    root.id() != ID_symbol || aggregate(root.type()) ||
    !formal_choice(root.type()).empty())
    exprs.ctx.gap(at, "aggregate or attributed net binding");
  return value;
}

void loweringt::instance_item(
  const InstanceSymbol &child,
  std::map<const syntax::SyntaxNode *, std::size_t> &groups)
{
  const auto *source = child.getSyntax();
  const auto *instance =
    source ? source->as_if<syntax::HierarchicalInstanceSyntax>() : nullptr;
  const auto *statement =
    instance && instance->parent
      ? instance->parent->as_if<syntax::HierarchyInstantiationSyntax>()
      : nullptr;
  if(
    !statement || !instance->decl ||
    statement->type.valueText() != child.getDefinition().name)
    ctx.gap(child.location, "module instance syntax");

  auto &module_items = current.items.module_items();
  const auto [group, inserted] = groups.emplace(statement, module_items.size());
  if(inserted)
  {
    verilog_instt inst;
    inst.module_base_name(std::string(child.getDefinition().name));
    inst.add_source_location() =
      location(ctx.sources, statement->type.location());
    instance_parameters(*statement, child, inst);
    module_items.push_back(std::move(inst));
  }

  verilog_inst_baset::instancet item;
  item.id(ID_inst);
  item.identifier(instance_name(child));
  item.base_name(ctx.symbols.lookup_ref(item.identifier()).base_name);
  item.module_identifier(module_name(child));
  item.instance_array() = typet{ID_nil};
  item.add_source_location() = location(ctx.sources, child.location);

  // A connected compound port expands low part first, an open one in
  // declaration order. Use the resolved formal even for positional syntax.
  bool named = std::any_of(
    child.body.getPortList().begin(),
    child.body.getPortList().end(),
    [](const Symbol *s) { return s->kind == SymbolKind::MultiPort; });
  for(const auto *connection : instance->connections)
  {
    for(const auto *group : connection->attributes)
      for(const auto *spec : group->specs)
        if(
          spec->name.valueText() != "async" &&
          !cdc_attribute(spec->name.valueText()))
          ctx.gap(
            connection->sourceRange().start(), "port connection attributes");
    if(
      !ctx.semantics.four_state &&
      connection->kind == syntax::SyntaxKind::WildcardPortConnection)
      ctx.recovery.widen(child.location, "wildcard port connection");
    named |= connection->kind == syntax::SyntaxKind::NamedPortConnection ||
             connection->kind == syntax::SyntaxKind::WildcardPortConnection;
  }

  // Slang returns one binding per formal in declaration order, including
  // open ports. Explicit .name and .name(expr) take precedence over .*.
  for(const auto *binding : child.getPortConnections())
  {
    if(binding->port.kind == SymbolKind::InterfacePort)
      continue;
    const auto *port = binding->port.as_if<PortSymbol>();
    if(!port || !port->internalSymbol)
      ctx.gap(child.location, "unbound port");
    const auto *actual = binding->getExpression();
    const auto formal_symbol =
      ctx.symbols
        .lookup_ref(ctx.identifiers.at(
          port->getInternalExpr() ? port : port->internalSymbol))
        .symbol_expr();
    exprt value = nil_exprt{};
    // Preserve the positional arity of open boundary ports.
    const bool connected = !cone || cone->live.contains(port);
    if(connected && actual)
    {
      if(port->direction != ArgumentDirection::In)
        if(const auto *assignment = actual->as_if<AssignmentExpression>())
          actual = &assignment->left();
      if(port->direction == ArgumentDirection::InOut)
      {
        if(actual->type->getBitWidth() != port->getType().getBitWidth())
          ctx.gap(child.location, "inout net width mismatch");
        value = net_binding(exprs, *actual);
      }
      else
        value = port->direction == ArgumentDirection::In
                  ? exprs.assignment_value(*actual, formal_symbol.type())
                  : exprs.expression(*actual, true);
      if(
        port->direction == ArgumentDirection::Out &&
        (aggregate(value.type()) || aggregate(formal_symbol.type()) ||
         value.type().get(ID_C_verilog_type) == ID_verilog_enum ||
         formal_symbol.type().get(ID_C_verilog_type) == ID_verilog_enum) &&
        !exprs.same_layout(value.type(), formal_symbol.type()) &&
        !(value.type() != formal_symbol.type() && actual->type->isIntegral() &&
          port->getType().isIntegral() && !actual->type->isEnum() &&
          !port->getType().isEnum() && value.type().id() != ID_bool &&
          (!port->getType().isSigned() ||
           actual->type->getBitWidth() <= port->getType().getBitWidth())))
        ctx.gap(
          child.location,
          value.type().id() == ID_array || formal_symbol.type().id() == ID_array
            ? "array output port conversion"
            : "aggregate or enum output port conversion");
    }
    else if(
      connected && port->direction == ArgumentDirection::In &&
      child.getDefinition().unconnectedDrive != UnconnectedDrive::None)
    {
      // The directive applies at the module definition (IEEE 1800 22.9).
      const auto &type = formal_symbol.type();
      if(aggregate(type) || type.get(ID_C_verilog_type) == ID_verilog_enum)
        ctx.gap(child.location, "unconnected drive on aggregate or enum input");
      const bool high =
        child.getDefinition().unconnectedDrive == UnconnectedDrive::Pull1;
      value = from_integer(high ? (type.id() == ID_bool ? 1 : -1) : 0, type);
    }
    if(named)
    {
      value = verilog_inst_baset::named_port_connectiont{
        formal_symbol, std::move(value)};
      // The native parser creates this wrapper without a type field.
      value.remove(ID_type);
    }
    item.connections().push_back(std::move(value));
  }
  to_verilog_inst(module_items[group->second])
    .instances()
    .push_back(std::move(item));
}

void loweringt::check_generate_loop(const GenerateBlockArraySymbol &loop) const
{
  if(
    !loop.valid || !loop.loopVariable || !loop.initialExpression ||
    !loop.iterExpression)
    ctx.gap(loop.location, "incomplete generate loop");
  // Native rejects a negative assignment even when the next condition
  // is false. Slang only records indices for iterations that ran.
  const auto initial = exprs.integer_constant(*loop.initialExpression);
  if(!initial || *initial < 0)
    ctx.gap(loop.location, "invalid genvar initializer");
  if(loop.entries.empty())
    return;
  EvalContext eval(current.names.scope->asSymbol());
  eval.pushEmptyFrame();
  const auto *last = loop.entries.back()->getArrayIndex();
  if(!last)
    ctx.gap(loop.location, "missing generate index");
  const auto *value = eval.createLocal(loop.loopVariable, *last);
  if(
    !loop.iterExpression->eval(eval) || !value->isInteger() ||
    value->integer().hasUnknown() || value->integer().isNegative())
    ctx.gap(loop.location, "invalid terminal genvar assignment");
}

void loweringt::scoped_items(
  const Scope &scope,
  const std::string &name,
  declaration_passt *declarations)
{
  const auto &block = scope.asSymbol();
  auto &names = current.names;
  if(declarations)
    ctx.add(
      current.named_symbol(ctx, name, typet{ID_named_block}, block.location));
  const auto *outer = names.scope;
  const auto length = names.prefix.size();
  const auto lexical_length = names.lexical_prefix.size();
  if(const auto *syntax = block.getSyntax())
    if(const auto *body = syntax->as_if<syntax::GenerateBlockSyntax>();
       body && body->beginName)
      names.lexical_prefix +=
        std::string(body->beginName->name.valueText()) + ".";
  names.scope = &scope;
  names.prefix += name + ".";
  verilog_module_exprt::module_itemst enclosing;
  enclosing.swap(current.items.module_items());
  members(scope, declarations);
  if(!declarations)
  {
    verilog_generate_blockt item{name, std::move(current.items.module_items())};
    item.add_source_location() = location(ctx.sources, block.location);
    enclosing.push_back(std::move(item));
  }
  enclosing.swap(current.items.module_items());
  current.last_declaration = nullptr;
  names.prefix.resize(length);
  names.lexical_prefix.resize(lexical_length);
  names.scope = outer;
}

void loweringt::declare_enum(
  const EnumType &enumeration,
  design_indext &builder)
{
  if(ctx.identifiers.count(&enumeration))
    return;
  auto at = enumeration.location;
  if(!enumeration.getSyntax())
    ctx.gap(at, "enum without declaration");
  const auto *spec = enumeration.getSyntax()->as_if<syntax::EnumTypeSyntax>();
  if(spec)
    builder.enum_bases[{current.names.prefix, spec}] = &enumeration;
  for(const auto &member : enumeration.values())
    if(member.getSyntax())
      builder.enumerators[{current.names.prefix, member.getSyntax()}].push_back(
        &member);
  auto raw = types.declaration_type(spec);
  if(!raw)
    ctx.gap(at, "enum syntax");
  auto &decl = to_verilog_enum_type(*raw);
  const auto name = current.names.prefix + id2string(decl.base_name());
  ctx.identifiers.emplace(&enumeration, name);
  const auto base = types.type(enumeration, at);
  size_t index = 0;
  for(const auto &member : enumeration.values())
  {
    ctx.check_attributes(member);
    const auto &value = member.getValue();
    if(!value.isInteger() || index >= decl.enum_names().size())
      ctx.gap(member.location, "enum value");
    auto &entry = decl.enum_names()[index++];
    auto symbol = current.named_symbol(
      ctx, std::string(member.name), base, member.location);
    if(entry.base_name() != symbol.base_name)
      ctx.gap(member.location, "expanded enumerator");
    symbol.is_file_local = true;
    symbol.is_macro = true;
    if(!ctx.semantics.four_state && value.hasUnknown())
      ctx.recovery.widen(member.location, "enumerator with X bits");
    symbol.value = exprs.x_constant(value.integer(), base, member.location);
    // Native records the literal text only for an initializer written as a
    // literal.
    if(
      entry.value().id() == ID_constant &&
      !entry.value().get_bool("#slang_evaluated") &&
      convert_integral_literal(id2string(entry.value().get(ID_value))).type() ==
        base)
      set_literal_spelling(symbol.value, entry.value().get(ID_value));
    entry.identifier(symbol.name);
    ctx.identifiers.emplace(&member, symbol.name);
    ctx.add(std::move(symbol));
  }
  if(index != decl.enum_names().size())
    ctx.gap(at, "unresolved enumerator");
  type_symbolt symbol{name, *raw, ID_Verilog};
  symbol.module = ctx.root;
  symbol.is_file_local = true;
  symbol.location = location(ctx.sources, at);
  ctx.add(std::move(symbol));
}

// A type parameter and its synthetic alias denote the same type in this
// instance. Later typedefs and type defaults can name earlier parameters.
void loweringt::declare_type_parameter(
  const TypeParameterSymbol &parameter,
  design_indext &builder)
{
  if(ctx.identifiers.count(&parameter))
    return;
  if(!ctx.semantics.multi_clock && !ctx.semantics.four_state)
    ctx.recovery.widen(parameter.location, "type parameter");
  const auto &target = parameter.targetType;
  if(const auto *enumeration = target.getType().as_if<EnumType>())
    declare_enum(*enumeration, builder);
  const auto &alias = parameter.getTypeAlias().as<TypeAliasType>();
  builder.type_parameters.emplace(&alias, &target);
  declare_typedef(alias);
  ctx.identifiers.emplace(&parameter, ctx.identifiers.at(&alias));
}

void loweringt::declare_typedef(const TypeAliasType &alias)
{
  if(ctx.identifiers.count(&alias))
    return;
  const auto *decl_syntax = alias.getSyntax();
  const auto &declared = types.alias_target(alias);
  const auto *written = declared.getTypeSyntax();
  if(
    !ctx.design.type_parameters.count(&alias) &&
    (!written || !decl_syntax ||
     decl_syntax->kind != syntax::SyntaxKind::TypedefDeclaration))
    ctx.gap(alias.location, "typedef");
  ctx.check_attributes(alias);
  // Resolve same-scope chained aliases target-first regardless of visit order.
  const auto ensure_target_typedef = [&](auto &self, const Type &t) -> void
  {
    if(const auto *ta = t.as_if<TypeAliasType>())
    {
      if(
        ta->getParentScope() == current.names.scope &&
        !ctx.identifiers.count(ta))
        declare_typedef(*ta);
    }
    else if(const auto *packed = t.as_if<PackedArrayType>())
      self(self, packed->elementType);
    else if(const auto *unpacked = t.as_if<FixedSizeUnpackedArrayType>())
      self(self, unpacked->elementType);
  };
  const auto &target = declared.getType();
  ensure_target_typedef(ensure_target_typedef, target);
  auto lowered = types.type(target, alias.location, nullptr, false, written);
  if(
    alias.getFirstForwardDecl() ||
    (written && written->kind == syntax::SyntaxKind::TypeReference) ||
    (!alias.isStruct() && !alias.isUnion() && !alias.isEnum() &&
     !(ctx.semantics.four_state && target.isUnpackedArray()) &&
     !((ctx.semantics.multi_clock || ctx.semantics.four_state) &&
       (ctx.design.type_parameters.count(&alias) || target.isIntegral()))))
    ctx.recovery.widen(alias.location, "typedef");
  auto symbol = current.named_symbol(
    ctx, std::string(alias.name), std::move(lowered), alias.location);
  symbol.is_type = true;
  symbol.is_macro = true;
  ctx.identifiers.emplace(&alias, symbol.name);
  ctx.add(std::move(symbol));
}

// Imports change lookup only. Slang binds every use to the original package
// symbol, so allocate one set of constants, types and function frames (26.3).
void loweringt::declare_package(
  const PackageSymbol &package,
  design_indext &builder)
{
  ctx.check_attributes(package);
  auto &names = current.names;
  names.scope = &package;
  names.module_source =
    package.getSyntax()->as_if<syntax::ModuleDeclarationSyntax>();
  names.lexical_prefix = std::string(package.name) + "::";
  names.prefix = "Verilog::" + names.lexical_prefix;
  names.instance_prefix_length = names.prefix.size();

  declaration_passt declarations{builder, {}, {}, {}};
  members(package, &declarations);
  for(const auto &sub : package.membersOfType<SubroutineSymbol>())
  {
    if(!builder.live_calls.contains(&sub))
      continue;
    if(!builder.pure_functions.contains(&sub))
      ctx.gap(
        sub.location, "impure package subroutine " + std::string(sub.name));
    rtl.subroutine_item(sub);
  }
  // Calls use the body stored on the function symbol. A package has no
  // module items to instantiate.
  current = module_contextt{};
}

// Compilation-unit typedefs (1800-2017 3.12.1). Native names them
// Verilog::$unit::<name> and resolves a type name in the module first, then
// in $unit. Each value keeps the type slang bound to it; the symbol serves
// the declarations that name the typedef.
void loweringt::declare_unit_types(
  const InstanceSymbol &top,
  design_indext &builder)
{
  auto &names = current.names;
  // Native's parser gives the enum and each label the raw scope "$unit::".
  const auto prefix = names.prefix, lexical = names.lexical_prefix;
  names.prefix = "Verilog::$unit::";
  names.lexical_prefix = "$unit::";
  // A compilation-unit checker that the selected top never instantiates is
  // the deliberate whole-design retry trigger of the retry tests. Used
  // checkers are lowered at their instances as before.
  std::set<const Symbol *> used;
  if(!cone)
    top.visit(makeVisitor(
      [&](auto &v, const CheckerInstanceSymbol &instance)
      {
        used.insert(&instance.body.checker);
        v.visitDefault(instance);
      }));
  for(const auto *unit : ctx.compilation.getCompilationUnits())
  {
    for(const auto &checker : unit->membersOfType<CheckerSymbol>())
      if(!used.count(&checker))
        ctx.gap(checker.location, "unused compilation-unit checker");
    // Enumerators first: an enum typedef's type needs its registered enum.
    for(const auto &entry : unit->membersOfType<TransparentMemberSymbol>())
      if(const auto *member = entry.wrapped.as_if<EnumValueSymbol>())
        declare_enum(
          member->getType().getCanonicalType().as<EnumType>(), builder);
    for(const auto &alias : unit->membersOfType<TypeAliasType>())
    {
      if(!ctx.semantics.four_state)
        ctx.recovery.widen(alias.location, "compilation-unit typedef");
      ctx.check_attributes(alias);
      auto symbol = current.named_symbol(
        ctx,
        std::string(alias.name),
        types.type(
          alias.targetType.getType(),
          alias.location,
          nullptr,
          false,
          alias.targetType.getTypeSyntax()),
        alias.location);
      symbol.is_type = true;
      symbol.is_macro = true;
      ctx.identifiers.emplace(&alias, symbol.name);
      ctx.add(std::move(symbol));
    }
  }
  names.prefix = prefix;
  names.lexical_prefix = lexical;
}

// Slang substitutes input actuals in each elaborated body, including
// bind products. Keep local storage and property names per instance.
void loweringt::checker_instance(
  const CheckerInstanceSymbol &s,
  declaration_passt *declarations)
{
  const auto &body = s.body;
  if(body.isProcedural)
    return; // Lower at the statement, under its procedural guard.
  if(s.name.empty())
    ctx.gap(s.location, "unnamed checker");
  if(declarations)
    ctx.recovery.widen(s.location, "checker instance");
  scoped_items(body, std::string(s.name), declarations);
  if(declarations)
    return;
  for(const auto &port : s.getPortConnections())
  {
    if(!port.attributes.empty() || port.getOutputInitialExpr())
      ctx.gap(s.location, "attributed or initialized checker port");
    if(port.formal.kind == SymbolKind::AssertionPort)
      continue;
    // Outputs have per-instance storage. Drive the actual in the
    // enclosing scope, leaving an open output local to the checker.
    const auto *actual = std::get<const Expression *>(port.actual);
    if(!actual)
      continue;
    if(const auto *a = actual->as_if<AssignmentExpression>())
      actual = &a->left();
    auto lhs = exprs.expression(*actual, true);
    auto rhs =
      ctx.symbols.lookup_ref(ctx.identifiers.at(&port.formal)).symbol_expr();
    if(
      actual->type->getBitWidth() !=
        port.formal.as<FormalArgumentSymbol>().getType().getBitWidth() ||
      aggregate(lhs.type()) || aggregate(rhs.type()))
      ctx.gap(s.location, "checker output conversion");
    auto &item =
      current.items.module_items().emplace_back(ID_continuous_assign);
    item.add_source_location() = location(ctx.sources, s.location);
    item.add_to_operands(
      equal_exprt{lhs, typecast_exprt::conditional_cast(rhs, lhs.type())});
  }
}

void loweringt::generate_loop(
  const GenerateBlockArraySymbol &loop,
  declaration_passt *declarations)
{
  const auto name = loop.getExternalName();
  if(declarations)
  {
    check_generate_loop(loop);
    ctx.add(
      current.named_symbol(ctx, name, typet{ID_named_block}, loop.location));
  }
  for(const auto *block : loop.entries)
  {
    ctx.check_attributes(*block);
    const auto *index = block->getArrayIndex();
    if(!index || index->hasUnknown() || index->isNegative())
      ctx.gap(loop.location, "invalid genvar index");
    scoped_items(
      *block,
      name + "[" + index->toString(LiteralBase::Decimal, false) + "]",
      declarations);
  }
}

// Lower a member that both passes over the module handle. Return whether
// `s` is one.
bool loweringt::nested_member(
  const Symbol &s,
  const Scope &scope,
  declaration_passt *declarations)
{
  if(const auto *array = s.as_if<InstanceArraySymbol>())
  {
    if(
      !ctx.semantics.four_state || array->elements.empty() ||
      array->elements.front()->kind != SymbolKind::PrimitiveInstance)
      ctx.recovery.widen(s.location, "instance array");
    // Each dimension is a scope. The leaf instances already have their
    // sliced or broadcast connections, including primitive terminals.
    members(*array, declarations);
  }
  else if(const auto *instance = s.as_if<CheckerInstanceSymbol>())
    checker_instance(*instance, declarations);
  else if(const auto *loop = s.as_if<GenerateBlockArraySymbol>())
    generate_loop(*loop, declarations);
  else if(const auto *block = s.as_if<GenerateBlockSymbol>())
  {
    if(!block->isUninstantiated)
      scoped_items(*block, block->getExternalName(), declarations);
  }
  else if(const auto *p = s.as_if<TypeParameterSymbol>())
  {
    if(declarations)
      declare_type_parameter(*p, declarations->builder);
    else if(!p->isLocalParam())
      parameter_kind(p->name, false);
  }
  else if(s.kind == SymbolKind::ForwardingTypedef)
  {
    // Slang checks the restriction and installs the completed alias in
    // the scope. Register it before any intervening declarations use it.
    const auto *target = scope.find(s.name);
    if(!target || target->kind != SymbolKind::TypeAlias)
      ctx.gap(s.location, "incomplete typedef");
    if(declarations)
      declare_typedef(target->as<TypeAliasType>());
  }
  else if(const auto *alias = s.as_if<TypeAliasType>())
  {
    if(declarations)
      declare_typedef(*alias);
    else
      declaration(
        ctx.symbols.lookup_ref(ctx.identifiers.at(alias)),
        ID_typedef,
        nullptr,
        alias->getSyntax(),
        alias->targetType.getTypeSyntax());
  }
  else
    return false;
  return true;
}

void loweringt::declare_member(const Symbol &s, declaration_passt &declarations)
{
  if(const auto *child = s.as_if<InstanceSymbol>())
    declarations.children.push_back(child);
  else if(const auto *p = s.as_if<ProceduralBlockSymbol>())
  {
    if(!cone)
      declarations.builder.index_process(current.names.module, *p);
    if(
      !ctx.design.gates.latches.contains(p) &&
      (p->procedureKind == ProceduralBlockKind::AlwaysLatch ||
       (p->procedureKind == ProceduralBlockKind::Always &&
        !p->isFromAssertion)))
      declare_latch(*p);
    // Event mode replays a legacy process on each of its edges.
    const bool ff = p->procedureKind == ProceduralBlockKind::AlwaysFF;
    const bool legacy = p->procedureKind == ProceduralBlockKind::Always;
    if(
      !p->isFromAssertion &&
      (ctx.semantics.multi_clock ? ff && ctx.semantics.four_state
                                 : ff || legacy))
      declare_reset(*p, declarations.builder);
    if(!p->isFromAssertion && !ctx.semantics.multi_clock && (ff || legacy))
      declarations.clocked.emplace_back(p, current.names.prefix);
  }
  else if(const auto *sub = s.as_if<SubroutineSymbol>())
    rtl.declare_subroutine(*sub, declarations.builder);
  else if(s.kind == SymbolKind::Genvar)
    ctx.add(current.named_symbol(
      ctx, std::string(s.name), verilog_genvar_typet{}, s.location));
  else if(
    (s.kind == SymbolKind::Net || s.kind == SymbolKind::Variable ||
     s.kind == SymbolKind::FormalArgument ||
     (s.kind == SymbolKind::Parameter &&
      !s.as<ParameterSymbol>().isFromGenvar())) &&
    !ctx.identifiers.count(&s))
    declare(s.as<ValueSymbol>(), nullptr, declarations);
}

// Connect the parts of a port concatenation to its formals.
void loweringt::multi_port(const MultiPortSymbol &port)
{
  for(const auto *part : port.ports)
    if(const auto *select = part->getInternalExpr())
    {
      const auto &formal = ctx.symbols.lookup_ref(ctx.identifiers.at(part));
      auto connection = equal_exprt{
        formal.symbol_expr(), exprs.expression(*select, formal.is_input)};
      if(formal.is_input)
        std::swap(connection.lhs(), connection.rhs());
      verilog_module_itemt item{ID_continuous_assign};
      item.operands().push_back(std::move(connection));
      item.add_source_location() = formal.location;
      current.items.module_items().push_back(std::move(item));
    }
}

void loweringt::continuous_assign(const ContinuousAssignSymbol &ca)
{
  const auto &a = ca.getAssignment().as<AssignmentExpression>();
  const auto [drive0, drive1] = ca.getDriveStrength();
  if(ca.getDelay() || drive0 || drive1)
    ctx.gap(ca.location, "delayed or strength-qualified continuous assignment");
  auto lhs = exprs.expression(a.left(), true);
  auto rhs = exprs.assignment_rhs(a, lhs.type());
  verilog_module_itemt item{ID_continuous_assign};
  item.operands().push_back(equal_exprt{std::move(lhs), std::move(rhs)});
  item.add_source_location() = location(ctx.sources, ca.location);
  current.items.module_items().push_back(std::move(item));
}

void loweringt::module_item(
  const Symbol &s,
  const Scope &scope,
  instance_groupst &groups)
{
  switch(s.kind)
  {
  case SymbolKind::Checker:
  case SymbolKind::AssertionPort:
    // The declaration and formals are consumed at each instance.
    break;
  case SymbolKind::LetDecl:
    // Slang substitutes the bound expression at each reference (11.12).
    ctx.recovery.widen(s.location, "let declaration");
    break;
  case SymbolKind::ExplicitImport:
  case SymbolKind::WildcardImport:
    // Imports only affect lookup. All uses have been bound by Slang.
    if(!ctx.semantics.multi_clock && !ctx.semantics.four_state)
      ctx.recovery.widen(s.location, "package import");
    break;
  case SymbolKind::Property:
  case SymbolKind::Sequence:
    sva.named_declaration(s);
    break;
  case SymbolKind::ClockingBlock:
    sva.clocking_item(s.as<ClockingBlockSymbol>());
    break;
  case SymbolKind::Subroutine:
    rtl.subroutine_item(s.as<SubroutineSymbol>());
    break;
  case SymbolKind::FormalArgument:
  case SymbolKind::Net:
  case SymbolKind::Variable:
    declaration_item(s.as<ValueSymbol>());
    break;
  case SymbolKind::DefParam:
  {
    // Slang applied the override before the parameter declaration pass.
    const auto *target = s.as<DefParamSymbol>().getTarget();
    if(!target || !ctx.identifiers.contains(target))
      ctx.gap(s.location, "unbound defparam");
    ctx.recovery.widen(s.location, "defparam");
    break;
  }
  case SymbolKind::Parameter:
    if(
      s.as<ParameterSymbol>().isPortParam() ||
      scope.asSymbol().kind != SymbolKind::InstanceBody ||
      !current.names.module_source ||
      !current.names.module_source->header->ports ||
      current.names.module_source->header->ports->kind !=
        syntax::SyntaxKind::NonAnsiPortList)
      parameter_item(s.as<ParameterSymbol>());
    break;
  case SymbolKind::MultiPort:
    multi_port(s.as<MultiPortSymbol>());
    break;
  case SymbolKind::Genvar:
  case SymbolKind::Port:
  case SymbolKind::InterfacePort:
  case SymbolKind::Modport:
  case SymbolKind::StatementBlock:
    // A block is lowered through the owning procedural statement.
    break;
  case SymbolKind::NetAlias:
  {
    // Slang checks the common net type and width (IEEE 1800 10.11).
    // Keep all names so drivers can be collected from either side.
    verilog_module_itemt item{ID_alias};
    item.add_source_location() = location(ctx.sources, s.location);
    for(const auto *ref : s.as<NetAliasSymbol>().getNetReferences())
      item.add_to_operands(net_binding(exprs, *ref));
    current.items.module_items().push_back(std::move(item));
    break;
  }
  case SymbolKind::ContinuousAssign:
    continuous_assign(s.as<ContinuousAssignSymbol>());
    break;
  case SymbolKind::ProceduralBlock:
    if(auto it = latches.find(&s.as<ProceduralBlockSymbol>());
       it != latches.end())
      rtl.latch(*it->first, it->second);
    else
      rtl.process(s.as<ProceduralBlockSymbol>());
    break;
  case SymbolKind::Instance:
    instance_item(s.as<InstanceSymbol>(), groups);
    break;
  case SymbolKind::PrimitiveInstance:
    primitive_item(s.as<PrimitiveInstanceSymbol>(), groups);
    break;
  case SymbolKind::EmptyMember:
    current.items.module_items().emplace_back(ID_verilog_empty_item);
    break;
  default:
    ctx.gap(s.location, "module member " + std::string(toString(s.kind)));
  }
}

void loweringt::members(const Scope &scope, declaration_passt *declarations)
{
  // Each iteration reuses the same syntax, but has its own item list.
  instance_groupst groups;
  // Slang flattens an explicit generate region into the enclosing scope.
  // The native module retains an unnamed wrapper around those items.
  const syntax::SyntaxNode *region = nullptr;
  verilog_module_exprt::module_itemst outer;
  const auto change_region = [&](const syntax::SyntaxNode *next)
  {
    if(region == next)
      return;
    auto &items = current.items.module_items();
    if(region)
    {
      verilog_generate_blockt wrapper{irep_idt{}, std::move(items)};
      wrapper.add_source_location() =
        location(ctx.sources, region->sourceRange().start());
      outer.push_back(std::move(wrapper));
      items.swap(outer);
    }
    if(next)
      items.swap(outer);
    region = next;
    current.names.generate_region = next != nullptr;
    current.last_declaration = nullptr;
    groups.clear();
  };
  current.last_declaration = nullptr;
  if(declarations)
    for(const auto &entry : scope.membersOfType<TransparentMemberSymbol>())
      if(const auto *member = entry.wrapped.as_if<EnumValueSymbol>())
        declare_enum(
          member->getType().getCanonicalType().as<EnumType>(),
          declarations->builder);
  // Validate even trailing defaults before lowering any property. Apply
  // them at each use: a followed-by may split into several independently
  // disabled paths, and a sequence cover needs a sequence-specific guard.
  if(!declarations)
    if(const auto *pending = ctx.compilation.getDefaultDisable(scope))
    {
      const auto *parent = scope.asSymbol().getParentScope();
      if(!parent || ctx.compilation.getDefaultDisable(*parent) != pending)
      {
        auto condition = sva.default_disable(*pending);
        if(scopes && scope.asSymbol().kind == SymbolKind::InstanceBody)
          (*scopes)[current.names.module].default_disable =
            std::move(condition);
      }
    }
  for(const auto &s : scope.members())
  {
    if(cone && scope.asSymbol().kind != SymbolKind::Package &&
       !cone->includes(s, declarations != nullptr))
      continue;
    if(!declarations && scope.asSymbol().kind == SymbolKind::InstanceBody)
    {
      const auto *node = s.getSyntax();
      if(node)
      {
        while(node && node->kind != syntax::SyntaxKind::GenerateRegion)
          node = node->parent;
        change_region(node);
      }
    }
    if(const auto *sub = s.as_if<SubroutineSymbol>();
       sub && !ctx.design.live_calls.contains(sub))
      continue;
    // Live references to package storage are rejected by index_live_calls.
    if(
      scope.asSymbol().kind == SymbolKind::Package &&
      (s.kind == SymbolKind::Variable || s.kind == SymbolKind::Net))
      continue;
    // Net and variable attributes are checked when declaring their symbols.
    if(s.kind != SymbolKind::Net && s.kind != SymbolKind::Variable)
      ctx.check_attributes(s);
    if(const auto *entry = s.as_if<TransparentMemberSymbol>();
       entry && entry->wrapped.kind == SymbolKind::EnumValue)
      continue;
    if(nested_member(s, scope, declarations))
      continue;
    if(declarations)
      declare_member(s, *declarations);
    else
      module_item(s, scope, groups);
  }
  change_region(nullptr);
}

void loweringt::lower_module(const InstanceSymbol &instance, module_typet mt)
{
  select_module(instance);
  if(current.names.module_source)
    nonansi_port_declarations(*current.names.module_source);
  const auto *clocks = ctx.design.clocks;
  if(!clocks || !clocks->replaces(instance))
    members(instance.body, nullptr);
  if(clocks)
    clocks->emit(instance, current.items);
  if(scopes)
    snapshot(instance);
  const auto module = module_name(instance);
  const irep_idt name = std::string(instance.getDefinition().name);
  symbolt module_symbol{module, std::move(mt), ID_Verilog};
  module_symbol.module = module;
  module_symbol.base_name = name;
  module_symbol.pretty_name = name;
  module_symbol.location =
    location(ctx.sources, instance.getDefinition().location);
  module_symbol.value = std::move(current.items);
  ctx.add(std::move(module_symbol));

  // Keep the native bind bookkeeping for every named instance.
  verilog_module_sourcet empty_module{name};
  apply_bind_directives(
    empty_module, name, instance_name(instance), ctx.symbols);
}

loweringt::loweringt(
  const driver::Driver &driver,
  const Compilation &c,
  message_handlert &m,
  bool strict,
  const design_indext &design)
  : ctx{driver.sourceManager, c, design, {strict}}, message(m)
{
}

symbol_tablet loweringt::run(
  const driver::Driver &driver,
  const Compilation &compilation,
  message_handlert &handler,
  bool strict,
  bool inject,
  const InstanceSymbol &top,
  const std::vector<std::string> &files,
  const cmdlinet &cmd,
  analysis::AnalysisManager &analysis,
  verilog_elaborationt &result,
  slang_scopest *snapshot_scopes,
  const clock_auditt &audit,
  const std::function<bool()> &native_retry,
  const slang_requestt *request)
{
  const auto *cone = request ? request->cone : nullptr;
  const bool cuts = cmd.isset("cutpoint") || (request && request->cli_cuts);
  design_indext local;
  auto &builder = cone ? cone->index : local;
  if(!cone)
    builder.derived_resets = audit.resets;
  else if(cuts)
  {
    local.reset_levels.swap(builder.reset_levels);
    local.reset_ports.swap(builder.reset_ports);
  }
  // A session lowers serially. Reuse the elaboration and clock indices,
  // discarding only the declaration pass's scratch data, also on failure.
  const ScopeGuard restore(
    [&]
    {
      if(!cone)
        return;
      if(cuts)
      {
        local.reset_levels.swap(builder.reset_levels);
        local.reset_ports.swap(builder.reset_ports);
      }
      builder.declaration_attributes.clear();
      builder.type_parameters.clear();
      builder.enumerators.clear();
      builder.enum_bases.clear();
      builder.reaches_recursion.clear();
      builder.value_returns.clear();
      builder.pure_functions.clear();
    });
  if(!cone && audit.domain() == clock_auditt::domaint::single)
  {
    builder.input_origins = audit.aliases;
    builder.gates = audit.gates;
  }
  loweringt lowering{driver, compilation, handler, strict, builder};
  lowering.cone = cone;
  if(cone)
  {
    result.abstract_model = true;
    result.deferred_assumptions = cone->deferred;
    lowering.abstract_symbols = &result.abstract_symbols;
  }
  lowering.ctx.semantics = result.semantics;
  lowering.ctx.recovery.four_state = result.semantics.four_state;
  std::optional<clock_passt> clocks;
  if(result.semantics.multi_clock)
    builder.event_clocks =
      &clocks.emplace(lowering.ctx, analysis, top, cmd, result);
  else if(cmd.isset("clock-aliases") || cmd.isset("clock-gate-contract"))
    builder.clocks = &clocks.emplace(lowering.ctx, analysis, top, cmd, result);
  builder.diagnostics = diagnostic_taskst::parse(cmd);
  builder.omit_reports = !strict && !builder.diagnostics.enabled;
  // Exact modes cannot omit qualifier checks, even with a default
  // arm: uniqueness still requires checking for overlapping matches.
  builder.check_qualifiers = cmd.isset("slang-check-qualifiers") ||
                             result.semantics.multi_clock ||
                             result.semantics.four_state;
  // No lost native verdict: an unsupported property still sends the
  // injected design to native as a whole, as the AssertionNoClock fallback.
  if((lowering.ctx.recovery.inject = inject))
    lowering.ctx.recovery.widen(top.location, "default clock injection");
  // The verdict of a property that the run does not check cannot be lost.
  lowering.ctx.recovery.listing =
    cmd.isset("show-properties") || cmd.isset("json-properties");
  for(const char *names : {"property", "checked-property"})
    if(cmd.isset(names))
    {
      auto &checked = lowering.ctx.recovery.checked;
      if(!checked)
        checked.emplace();
      checked->insert(
        cmd.get_values(names).begin(), cmd.get_values(names).end());
    }
  lowering.scopes = snapshot_scopes;
  lowering.analysis_manager = &analysis;
  // Ignoring initialization or cutting state can remove the first-frame guard.
  if(!cmd.isset("ignore-initial") && !cuts)
    lowering.sva.history_drivers = &analysis;
  if(!cone)
    lowering.index_design(
      builder, top, cuts ? "" : request ? request->reset : slang_reset(cmd));
  auto modules = lowering.build_index(builder, top, files);
  return lowering.lower_modules(modules, native_retry);
}

void loweringt::index_design(
  design_indext &builder,
  const InstanceSymbol &top,
  std::string reset)
{
  // Standalone EBMC cuts do not consult Crisp's protected port set.
  builder.index_top_inputs(top);
  if(!reset.empty())
    builder.index_reset(top, std::move(reset));
  index_blocks(builder);
  sva.index_assertion_locals(top, builder);
  builder.index_zero_delay(top, ctx.compilation);
  builder.index_live_calls(top, ctx);
}

std::vector<loweringt::modulet> loweringt::build_index(
  design_indext &builder,
  const InstanceSymbol &top,
  const std::vector<std::string> &files)
{
  for(const auto &file : files)
    builder.input_paths.emplace(std::filesystem::weakly_canonical(file), file);
  for(const auto *unit : ctx.compilation.getCompilationUnits())
    for(const auto &package : unit->membersOfType<PackageSymbol>())
      declare_package(package, builder);
  declare_unit_types(top, builder);
  std::vector<modulet> modules;
  declare_modules(top, modules, builder);
  if(builder.clocks)
    builder.clocks->check_domains();
  if(cone ? cone->flat : modules.size() == 1)
    sva.flat_scope = &top.body;
  return modules;
}

symbol_tablet loweringt::lower_modules(
  std::vector<modulet> &modules,
  const std::function<bool()> &native_retry)
{
  for(auto &[instance, type] : modules)
    lower_module(*instance, std::move(type));
  const auto &recovery = ctx.recovery;
  if(ctx.semantics.multi_clock || ctx.semantics.four_state)
  {
    if(!recovery.omissions.empty())
      ctx.gap(
        recovery.omissions.begin()->first, recovery.omissions.begin()->second);
    if(recovery.first_widening)
      ctx.gap(
        recovery.first_widening->first,
        recovery.first_widening->second + (ctx.semantics.multi_clock
                                             ? " in --slang-multi-clock"
                                             : " in --four-state"));
    if(!recovery.property_gaps.empty())
      throw recovery.property_gaps.front();
  }
  for(const auto &[at, what] : recovery.widenings)
  {
    auto &status = message.status();
    status.source_location = location(ctx.sources, at);
    status << "slang [widening] " << what << messaget::eom;
  }
  for(const auto &[at, what] : recovery.omissions)
  {
    auto &warning = message.warning();
    warning.source_location = location(ctx.sources, at);
    warning << "slang [omission] " << what << messaget::eom;
  }
  // No lost native verdict: with an unsupported property that the run checks,
  // a design that a widening used to send to native still takes the
  // whole-design fallback. Native cannot check a property with a timing gap,
  // or a design that it cannot read: keep the property unsupported.
  if(
    recovery.first_widening && !recovery.checked_gaps.empty() &&
    (recovery.inject ||
     (std::none_of(
        recovery.checked_gaps.begin(),
        recovery.checked_gaps.end(),
        [](const lowering_gapt &g) { return g.kind == gap_kindt::timing; }) &&
      native_retry())))
    ctx.gap(
      recovery.first_widening->first,
      recovery.first_widening->second + " with an unsupported " +
        recovery.checked_gaps.front().construct);
  for(const auto &gap : recovery.property_gaps)
  {
    auto &warning = message.warning();
    warning.source_location = gap.location;
    warning << "slang frontend: unsupported " << gap.construct << messaget::eom;
  }
  return std::move(ctx.symbols);
}
} // namespace slang_to_ebmc
