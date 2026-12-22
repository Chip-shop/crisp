#include "slang_expr.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/mathematical_types.h>

#include <slang/ast/EvalContext.h>
#include <slang/diagnostics/ExpressionsDiags.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <verilog/aval_bval_encoding.h>
#include <verilog/convert_literals.h>
#include <verilog/verilog_bits.h>

#include "slang_clock.h"

namespace slang_to_ebmc
{
exprt node(irep_idt id, typet type, exprt::operandst operands)
{
  exprt out(id, std::move(type));
  out.operands() = std::move(operands);
  return out;
}

exprt boolean(exprt value, bool four_state)
{
  if(four_state && is_four_valued(value))
    return typecast_exprt{std::move(value), bool_typet{}};
  if(
    value.id() == ID_verilog_logical_equality ||
    value.id() == ID_verilog_logical_inequality)
    return typecast_exprt{std::move(value), bool_typet{}};
  if(is_four_valued(value))
    throw lowering_gapt{
      value.source_location(), "four-state Boolean conversion"};
  // The shared aggregate-to-bool cast extracts bit zero. A condition tests
  // the whole packed value, unlike an assignment to a scalar.
  if(value.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    value = typecast_exprt{
      value,
      unsignedbv_typet{numeric_cast_v<size_t>(verilog_bits(value.type()))}};
  if(aggregate(value.type()))
    throw lowering_gapt{
      value.source_location(),
      "packed " + id2string(value.type().id()) + " condition"};
  if(value.type().id() == ID_bool)
    return value;
  mp_integer integer;
  if(value.is_constant() && !to_integer(to_constant_expr(value), integer))
    return integer != 0 ? exprt{true_exprt{}} : exprt{false_exprt{}};
  return typecast_exprt{std::move(value), bool_typet{}};
}

std::optional<int64_t>
expr_lowerert::integer_constant(const Expression &e, bool conditional) const
{
  EvalContext context(current.names.scope->asSymbol());
  const auto value = e.eval(context);
  if(!value.isInteger())
    return {};
  const auto &number = value.integer();
  // An X/Z selector merges the two arms. It never picks one statically.
  if(number.hasUnknown())
  {
    if(conditional)
      return {};
    ctx.gap(e.sourceRange.start(), "unknown integer constant");
  }
  const auto result = number.as<int64_t>();
  if(!result || (!number.isSigned() && *result < 0))
    ctx.gap(e.sourceRange.start(), "unknown or oversized integer constant");
  return result;
}

int64_t expr_lowerert::part_select_bound(const Expression &e) const
{
  if(const auto value = integer_constant(e))
    return *value;
  ctx.gap(e.sourceRange.start(), "nonconstant or oversized part-select bound");
}

void expr_lowerert::check_index(
  const Expression &selected,
  int64_t index,
  SourceLocation at) const
{
  const auto range = selected.type->getFixedRange();
  if(index < range.lower() || index > range.upper())
    ctx.gap(at, "constant out-of-range select");
}

std::string expr_lowerert::spelling(const Expression &expr) const
{
  // Slang can attach the cast's parentheses to the operand. EBMC's
  // literal converter expects just the literal tokens.
  const auto *literal = expr.syntax;
  while(const auto *parens =
          literal->as_if<syntax::ParenthesizedExpressionSyntax>())
    literal = parens->expression.get();
  using K = syntax::SyntaxKind;
  // Slang can attach a formal's name or a let invocation to the expanded
  // literal. Its value is bound, but there are no literal tokens to parse.
  if(
    literal->kind == K::IdentifierName ||
    literal->kind == K::InvocationExpression || literal->kind == K::ScopedName)
    return {};
  if(
    literal->kind != K::IntegerLiteralExpression &&
    literal->kind != K::IntegerVectorExpression &&
    literal->kind != K::UnbasedUnsizedLiteralExpression)
    ctx.gap(expr.sourceRange.start(), "nonliteral integer syntax");
  auto text =
    syntax::SyntaxPrinter{}.setIncludeTrivia(false).print(*literal).str();
  // Native includes the optional leading horizontal whitespace in the
  // token for a based number with no size (but not in 'x or 'z).
  if(text.size() > 2 && text.front() == '\'')
  {
    std::string_view space;
    for(const auto &trivia : literal->getFirstToken().trivia())
      space = trivia.kind == parsing::TriviaKind::Whitespace
                ? trivia.getRawText()
                : std::string_view{};
    text.insert(0, space);
  }
  return text;
}

// Recover a Boolean before a context-driven unsigned extension.
static const exprt *
extended_scalar(const Expression &source, const exprt &value)
{
  const auto *conversion = source.as_if<ConversionExpression>();
  if(
    !conversion || !conversion->isImplicit() || value.id() != ID_typecast ||
    value.type().id() != ID_unsignedbv)
    return nullptr;
  const auto &op = to_typecast_expr(value).op();
  return op.type().id() == ID_bool ? &op : nullptr;
}

// Packed dimensions inherit the sign of the innermost vector (7.4.1).
// Keep the shape until an integral operator needs the whole value.
static auto &packed_base(auto &type)
{
  auto *base = &type;
  while(base->get(ID_C_verilog_type) == ID_verilog_packed_array)
    base = &to_verilog_array_type(*base).element_type();
  return *base;
}

static typet integral_type(const typet &type)
{
  if(
    type.get(ID_C_verilog_type) == ID_verilog_packed_array ||
    ((type.id() == ID_struct || type.id() == ID_union) &&
     type.get_bool(ID_packed)))
  {
    const auto width = numeric_cast_v<std::size_t>(verilog_bits(type));
    const auto &base = packed_base(type);
    if(base.id() == ID_signedbv || base.get_bool(ID_signed))
      return signedbv_typet{width};
    return unsignedbv_typet{width};
  }
  return type;
}

static exprt integral_operand(const exprt &value)
{
  if(value.type().get(ID_C_verilog_type) == ID_verilog_enum)
  {
    auto base = value.type();
    base.remove(ID_C_identifier);
    base.remove(ID_C_verilog_type);
    return typecast_exprt{value, base};
  }
  return typecast_exprt::conditional_cast(value, integral_type(value.type()));
}

// A conversion consumes the unknown result of a read or division. Follow
// representation casts only: indices and divisors retain their own domains.
static void zero_unknown_result(exprt &value, const lowering_contextt &ctx)
{
  if(ctx.semantics.four_state)
    return;
  auto *op = &value;
  while(op->id() == ID_typecast)
    op = &to_typecast_expr(*op).op();
  if(is_free_x_read(*op))
    set_zero_x_read(*op);
  else if(op->id() == ID_symbol)
  {
    const auto it = ctx.udp_ones.find(to_symbol_expr(*op).identifier());
    if(it != ctx.udp_ones.end())
      *op = it->second;
    else
      set_zero_x_read(*op); // Resolve a blocking capture in RTL.
  }
}

// Convert X/Z to zero before selecting the low bit of a two-state
// assignment. A cast directly to bool would test the entire vector.
static exprt assignment_bit(exprt value, const typet &target)
{
  if(is_four_valued(value) && !is_four_state_vector(target))
    value = verilog_explicit_type_cast_exprt{
      typecast_exprt{std::move(value), unsignedbv_typet{1}},
      unsignedbv_typet{1}};
  return extractbit_exprt{std::move(value), from_integer(0, integer_typet{})};
}

// Ordinary irep equality skips comment keys, including array kind and
// direction. Both are significant at every dimension.
bool expr_lowerert::same_layout(const typet &lhs, const typet &rhs)
{
  if(lhs.id() != rhs.id())
    return false;
  if(
    lhs.get(ID_C_verilog_type) == ID_verilog_enum ||
    rhs.get(ID_C_verilog_type) == ID_verilog_enum)
    return lhs == rhs &&
           lhs.get(ID_C_verilog_type) == rhs.get(ID_C_verilog_type) &&
           lhs.get(ID_C_identifier) == rhs.get(ID_C_identifier);
  if(lhs.id() == ID_struct || lhs.id() == ID_union)
  {
    const auto &a = to_struct_union_type(lhs).components();
    const auto &b = to_struct_union_type(rhs).components();
    if(
      lhs.get_bool(ID_packed) != rhs.get_bool(ID_packed) ||
      lhs.get_bool(ID_signed) != rhs.get_bool(ID_signed) ||
      a.size() != b.size())
      return false;
    for(size_t i = 0; i < a.size(); ++i)
      if(
        a[i].get_name() != b[i].get_name() ||
        !same_layout(a[i].type(), b[i].type()))
        return false;
    return true;
  }
  if(lhs.id() != ID_array)
    return lhs == rhs;
  const auto &a = to_verilog_array_type(lhs);
  const auto &b = to_verilog_array_type(rhs);
  return a.is_packed() == b.is_packed() && a.size_int() == b.size_int() &&
         a.offset() == b.offset() && a.increasing() == b.increasing() &&
         same_layout(a.element_type(), b.element_type());
}

// Slang may flatten the operand in its assignment or case context. Keep
// explicit casts as boundaries, but check through implicit conversions.
std::optional<irep_idt> expr_lowerert::aggregate_kind(
  const Expression &source,
  const exprt &value) const
{
  if(aggregate(value.type()))
    return value.type().id();
  const auto &operand = source.unwrapImplicitConversions();
  auto original = types.type(*operand.type, operand.sourceRange.start());
  if(aggregate(original))
    return original.id();
  return {};
}

// Unpacked arrays store the leftmost element at internal index zero.
// Native bit-vector casts put that element at the LSB. Reverse each
// unpacked dimension on the way into or out of an MSB-first stream.
static exprt bitstream_order(exprt value)
{
  const auto &type = value.type();
  exprt::operandst parts;
  if(type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    const auto &array = to_verilog_array_type(type);
    for(auto i = array.size_int(); i > 0; --i)
      parts.push_back(bitstream_order(
        index_exprt{value, from_integer(i - 1, array.index_type())}));
    return array_exprt{std::move(parts), array};
  }
  if(type.id() == ID_struct && !type.get_bool(ID_packed))
  {
    for(const auto &field : to_struct_type(type).components())
      parts.push_back(bitstream_order(member_exprt{value, field}));
    return struct_exprt{std::move(parts), to_struct_type(type)};
  }
  return value;
}

// Select by position from the left bound, regardless of declaration direction.
static exprt unpacked_element(const exprt &value, const mp_integer &position)
{
  const auto &array = to_verilog_array_type(value.type());
  const auto index =
    array.offset() +
    (array.increasing() ? position : array.size_int() - 1 - position);
  return verilog_bit_select_exprt{
    value, from_integer(index, integer_typet{}), array.element_type()};
}

exprt expr_lowerert::aggregate_conversion(
  exprt value,
  const typet &target,
  SourceLocation at) const
{
  if(same_layout(value.type(), target))
    return value;
  // Unpacked slices pair elements from the left even when the ranges
  // differ only in direction, which irep equality ignores.
  if(value.type() == target)
  {
    if(target.get(ID_C_verilog_type) != ID_verilog_unpacked_array)
      ctx.gap(at, "array kind or direction conversion");
    if(!ctx.semantics.four_state)
      ctx.recovery.widen(at, "unpacked array direction conversion");
  }
  if(
    (target.id() == ID_struct && !target.get_bool(ID_packed)) ||
    (value.type().id() == ID_struct && !value.type().get_bool(ID_packed)))
    ctx.gap(at, "unpacked struct conversion");
  if(target.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    if(value.type().get(ID_C_verilog_type) != ID_verilog_unpacked_array)
      ctx.gap(at, "unpacked array conversion");
    const auto &src = to_verilog_array_type(value.type());
    const auto &dest = to_verilog_array_type(target);
    if(
      src.size_int() != dest.size_int() ||
      (!same_layout(src.element_type(), dest.element_type()) &&
       dest.element_type().get(ID_C_verilog_type) !=
         ID_verilog_unpacked_array &&
       !(dest.element_type().get(ID_C_verilog_type) ==
           ID_verilog_packed_array &&
         is_signed_or_unsigned_bitvector(src.element_type()) &&
         verilog_bits(src.element_type()) ==
           verilog_bits(dest.element_type()))))
      ctx.gap(at, "array element conversion");
    // Unpacked assignment pairs elements from the left of each range.
    exprt::operandst elements;
    const auto size = src.size_int();
    for(mp_integer i = 0; i < size; ++i)
      elements.push_back(aggregate_conversion(
        unpacked_element(value, i), dest.element_type(), at));
    return array_exprt{std::move(elements), dest};
  }
  if(value.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    ctx.gap(at, "unpacked array used as a vector");
  value = integral_operand(value);
  // Repacking extracts bits with zero padding. Extend a signed RHS first.
  if(
    aggregate(target) && value.type().id() == ID_signedbv &&
    verilog_bits(target) > verilog_bits(value.type()))
    value = typecast_exprt{std::move(value), integral_type(target)};
  return typecast_exprt::conditional_cast(value, target);
}

bool array_query(std::string_view name)
{
  return name == "$bits" || name == "$left" || name == "$right" ||
         name == "$low" || name == "$high" || name == "$increment" ||
         name == "$size" || name == "$dimensions" ||
         name == "$unpacked_dimensions";
}

system_functiont system_function(std::string_view name)
{
  if(name == "$signed" || name == "$unsigned")
    return system_functiont::signedness_cast;
  if(
    name == "$past" || name == "$rose" || name == "$fell" ||
    name == "$stable" || name == "$changed" || name == "$sampled" ||
    name == "triggered")
    return system_functiont::sampled;
  if(
    name == "$isunknown" || name == "$countones" || name == "$onehot" ||
    name == "$onehot0" || name == "$clog2" || name == "$rtoi" ||
    array_query(name))
    return system_functiont::bit_vector;
  if(
    name == "first" || name == "last" || name == "num" || name == "next" ||
    name == "prev")
    return system_functiont::enum_method;
  if(name == "$countbits")
    return system_functiont::countbits;
  return system_functiont::unknown;
}

exprt expr_lowerert::enum_method(const CallExpression &call) const
{
  const auto at = call.sourceRange.start();
  const auto args = call.arguments();
  const auto name = call.getSubroutineName();
  if(args.empty() || !args.front()->type->isEnum())
    ctx.gap(at, "non-enum method");
  const auto result = types.type(*call.type, at);
  // first, last and num query the type without evaluating the receiver.
  if(name != "next" && name != "prev")
  {
    EvalContext eval(current.names.scope->asSymbol());
    const auto value = call.eval(eval);
    if(!value.isInteger())
      ctx.gap(at, "unresolved enum query");
    return types.literal(value.integer(), result, at);
  }

  if(has_effect(call, false, &ctx.design))
    ctx.gap(at, "effectful enum traversal");
  const auto &type = args.front()->type->getCanonicalType().as<EnumType>();
  exprt::operandst values;
  for(const auto &member : type.values())
    values.push_back(types.literal(member.getValue().integer(), result, at));

  // Map the sparse encoding to its declaration index. Slang binds the
  // count as int unsigned. Keep a carry bit for addition before wrapping.
  const unsignedbv_typet index{33};
  const auto size = from_integer(values.size(), index);
  const auto value = expression(*args.front());
  exprt position = size;
  for(size_t i = 0; i < values.size(); ++i)
    position = if_exprt{
      equal_exprt{value, values[i]},
      from_integer(i, index),
      std::move(position)};
  exprt step = args.size() == 2
                 ? typecast_exprt::conditional_cast(expression(*args[1]), index)
                 : from_integer(1, index);
  if(name == "prev")
    step = minus_exprt{size, mod_exprt{step, size}};
  auto selected = if_exprt{
    equal_exprt{position, size},
    size,
    mod_exprt{plus_exprt{position, std::move(step)}, size}};

  // An invalid receiver returns the enum default, zero for a two-state
  // base or a fresh X through the normal out-of-bounds read path.
  if(!type.isFourState)
    values.push_back(from_integer(0, result));
  verilog_array_typet table{
    ID_verilog_unpacked_array, result, values.size(), 0, true};
  verilog_bit_select_exprt lookup{
    array_exprt{std::move(values), table}, std::move(selected), result};
  if(type.isFourState)
    set_free_x_read(lookup);
  return lookup;
}

exprt expr_lowerert::bit_vector_call(const CallExpression &call) const
{
  const auto at = call.sourceRange.start();
  const auto name = call.getSubroutineName();
  const auto result = types.type(*call.type, at);
  // A fixed-size query inspects the elaborated type, not the runtime
  // value. Slang also resolves the optional dimension in this scope.
  if(array_query(name))
  {
    if(ctx.semantics.four_state)
    {
      EvalContext eval(current.names.scope->asSymbol());
      auto value = call.eval(eval);
      if(
        value.isInteger() && !value.hasUnknown() &&
        eval.getAllDiagnostics().empty())
        return types.literal(value.integer(), result, at);
    }
    else if(const auto n = integer_constant(call))
      return from_integer(*n, result);
    ctx.gap(at, "nonconstant " + std::string(name));
  }
  if(call.arguments().size() != 1 || has_effect(call, false))
    ctx.gap(at, "bit-vector system function argument");
  const auto &arg = *call.arguments().front();
  if(name == "$clog2" || name == "$rtoi")
  {
    if(const auto n = integer_constant(call))
      return from_integer(*n, result);
    if(name == "$rtoi")
      ctx.gap(at, "nonconstant $rtoi");
  }
  if(!arg.type->isIntegral())
    ctx.gap(at, "nonintegral bit-vector system function argument");
  auto value = integral_operand(expression(arg));
  if(ctx.semantics.four_state)
  {
    verilog_function_callt result_call;
    result_call.function() = verilog_identifier_exprt{std::string(name)};
    result_call.function().remove(ID_type);
    result_call.type() = result;
    if(value.is_boolean())
      value = typecast_exprt{std::move(value), unsignedbv_typet{1}};
    result_call.arguments().push_back(std::move(value));
    // Like $countones, these observations ignore X and Z (20.9).
    if(name == "$onehot" || name == "$onehot0")
    {
      result_call.function().set(ID_base_name, "$countones");
      result_call.type() = unsignedbv_typet{32};
      return binary_relation_exprt{
        result_call,
        name == "$onehot" ? ID_equal : ID_le,
        from_integer(1, result_call.type())};
    }
    return result_call;
  }
  if(name == "$isunknown")
  {
    // An integer power is either fully known or all X.
    if(const auto *b = arg.as_if<BinaryExpression>();
       b && b->op == BinaryOperator::Power)
    {
      if(!is_four_valued(value))
        return false_exprt{};
      auto x =
        constant_exprt{std::string(arg.type->getBitWidth(), 'x'), value.type()};
      return node(
        ID_verilog_case_equality,
        bool_typet{},
        {std::move(value), std::move(x)});
    }
    // Storage projects logic to two states. Its original X/Z bits cannot
    // be recovered from the projected value.
    if(arg.type->isFourState())
      ctx.gap(at, "four-state $isunknown argument");
    return false_exprt{};
  }
  if(is_four_valued(value))
    ctx.gap(at, "four-state bit-vector system function argument");
  const auto width = arg.type->getBitWidth();
  const unsignedbv_typet bits{width};
  value = typecast_exprt::conditional_cast(value, bits);
  if(name == "$countones")
    return popcount_exprt{std::move(value), result};
  if(name == "$onehot")
    return onehot_exprt{std::move(value)};
  if(name == "$onehot0")
    return onehot0_exprt{std::move(value)};

  // $clog2 treats the argument as unsigned. For n > 0 the answer is
  // the number of significant bits of n-1, including zero bits for n=1.
  PRECONDITION(name == "$clog2");
  auto zeros = count_leading_zeros_exprt{
    minus_exprt{value, from_integer(1, bits)}, true, result};
  return if_exprt{
    equal_exprt{value, from_integer(0, bits)},
    from_integer(0, result),
    minus_exprt{from_integer(width, result), std::move(zeros)}};
}

exprt expr_lowerert::sampling_edge(const TimingControl &control) const
{
  if(const auto *block = clocking_reference(control))
    return sampling_edge(block->getEvent());
  const auto at = control.sourceRange.start();
  const auto *event = control.as_if<SignalEventControl>();
  if(
    !event ||
    (event->edge != EdgeKind::PosEdge && event->edge != EdgeKind::NegEdge) ||
    event->iffCondition || event->expr.type->getBitWidth() != 1 ||
    has_effect(event->expr, false))
    ctx.timing_gap(at, "expected a scalar unqualified edge");
  auto level = expression(event->expr);
  if(const auto *source = ctx.design.event_clocks->event_source(event->expr))
    level = ctx.symbols.lookup_ref(ctx.identifiers.at(source)).symbol_expr();
  auto edge = node(
    event->edge == EdgeKind::PosEdge ? ID_posedge : ID_negedge,
    bool_typet{},
    {std::move(level)});
  edge.add_source_location() = location(ctx.sources, at);
  return edge;
}

exprt expr_lowerert::sampled_call(const CallExpression &call) const
{
  const auto at = call.sourceRange.start();
  if(ctx.semantics.multi_clock && !samples.edge)
    ctx.timing_gap(at, "sampled history outside a clocked predicate");
  const auto name = call.getSubroutineName();
  // Concurrent assertion operands already denote the current sampled
  // frame. There is no history register for $sampled (16.9.3).
  if(name == "$sampled")
  {
    if((!samples.active && !samples.edge) || call.arguments().size() != 1)
      ctx.timing_gap(at, "unclocked or malformed $sampled");
    auto value = expression(*call.arguments().front());
    if(samples.control)
    {
      // Preserve an explicit sample inside an otherwise unsampled disable.
      auto sample =
        node(ID_verilog_sample_history, value.type(), {*samples.edge, value});
      sample.set(ID_function, "$sampled");
      return sample;
    }
    return value;
  }
  if(name == "triggered")
  {
    const auto it = samples.triggered.find(&call);
    if(it == samples.triggered.end())
      ctx.gap(at, "unbound sequence trigger");
    return it->second;
  }
  const bool past = name == "$past";
  const bool four = ctx.semantics.four_state;
  // Separate instance bodies require a verified shared sampling clock.
  if(!samples.edge && !samples.shared)
    ctx.timing_gap(at, "sampled history across instances");
  auto args = call.arguments();
  // In explicit slots, a legal argument event belongs only to this call.
  const bool explicit_clock =
    args.back()->kind == ExpressionKind::ClockingEvent;
  if(samples.control && !explicit_clock)
    ctx.timing_gap(at, "unclocked history in assertion control");
  if(explicit_clock)
  {
    if(!samples.active && !samples.edge)
      ctx.timing_gap(at, "explicit sampling clock outside an assertion");
    args = args.first(args.size() - 1);
  }
  const auto present = [&](size_t i)
  { return i < args.size() && args[i]->kind != ExpressionKind::EmptyArgument; };
  const bool gated = present(2);
  // With no explicit event the gate advances on the verified assertion
  // clock. Procedural history alone cannot establish this event.
  if(gated && !samples.active && !samples.edge)
    ctx.timing_gap(at, "sample gate outside a clocked assertion");

  const auto depth =
    present(1) ? integer_constant(*args[1]) : std::optional<int64_t>{1};
  if(!depth || *depth <= 0)
    ctx.gap(at, "invalid sample depth");
  if(*depth > 4096)
    ctx.gap(at, "$past depth exceeds 4096 cycles");

  // In binary mode some operands still require proven warm history.
  const auto *operand = args[0];
  while(const auto *wrapper = operand->as_if<CallExpression>())
  {
    if(
      !wrapper->isSystemCall() || wrapper->getSubroutineName() != "$sampled" ||
      wrapper->arguments().size() != 1)
      break;
    operand = wrapper->arguments().front();
  }
  const auto &input = *operand;
  if(!input.type->isIntegral())
    ctx.timing_gap(at, "non-two-state sample");
  // The observable async-reset wire has no declaration initializer of its
  // own. For cold history use the declared default, never the reset mux.
  std::optional<exprt> cold;
  const auto *ref = input.as_if<NamedValueExpression>();
  if(
    !four && past && samples.active && ref && !ctx.reset_targets.empty() &&
    (ctx.reset_targets.contains(&ref->symbol) ||
     ctx.design.top_inputs.contains(&ref->symbol)))
  {
    const auto &symbol =
      ctx.symbols.lookup_ref(ctx.identifiers.at(&ref->symbol));
    if(const auto *init = ref->symbol.getInitializer())
    {
      EvalContext eval(current.names.scope->asSymbol());
      const auto value = init->eval(eval);
      if(
        aggregate(symbol.type) || !value.isInteger() ||
        value.integer().hasUnknown() || !eval.getAllDiagnostics().empty())
        ctx.timing_gap(at, "nonconstant cold sample");
      cold = types.literal(value.integer(), symbol.type, at);
    }
    else if(input.type->isFourState())
      cold =
        nondet_symbol_exprt{id2string(symbol.name) + "::cold", symbol.type};
  }
  if(
    !four && (samples.edge ? !past : explicit_clock || gated) && ref &&
    input.type->isFourState() && ctx.design.top_inputs.contains(&ref->symbol))
  {
    // A binary input differs from its pre-simulation X on the first tick.
    const auto value = expression(input);
    if(past)
      cold = nondet_symbol_exprt{
        id2string(ctx.identifiers.at(&ref->symbol)) + "::cold", value.type()};
    else if(name == "$stable" || name == "$changed")
      cold = name == "$stable" ? exprt{false_exprt{}} : exprt{true_exprt{}};
    else
    {
      exprt lsb =
        value.type().id() == ID_bool ? value : extractbit_exprt{value, 0};
      cold = name == "$rose" ? lsb : not_exprt{lsb};
    }
  }
  if(!four && !samples.edge && gated && input.type->isFourState() && !cold)
    ctx.timing_gap(at, "unknown gated sample default");
  const bool rose = samples.monitor && name == "$rose" && ref &&
                    ctx.design.top_inputs.contains(&ref->symbol) &&
                    input.type->isFourState() && input.type->getBitWidth() == 1;
  bool unknown = false;
  if(
    !four && !samples.edge &&
    (!samples.active || (input.type->isFourState() && !cold && !rose)))
  {
    const auto frame = samples.frames.find(&call);
    if(
      (!past && (!samples.active || name != "$stable")) ||
      frame == samples.frames.end() || *depth > frame->second)
    {
      // No declaration default exists for a sampled monitor expression.
      // Keep the old guard for procedural history and direct signal reads.
      if(!samples.monitor || !past || ref)
        ctx.timing_gap(at, "non-two-state sample");
      unknown = true;
    }
  }
  input.visit(makeVisitor(
    [&](auto &v, const CallExpression &nested)
    {
      if(
        !nested.isSystemCall() || system_function(nested.getSubroutineName()) !=
                                    system_functiont::bit_vector)
        ctx.gap(at, "nested sampled call");
      v.visitDefault(nested);
    }));
  auto value = expression(input);
  if(aggregate(value.type()) && past && samples.monitor)
  {
    // Packed lane arrays have an integral sampling order.
    value = integral_operand(value);
    if(cold)
      cold = integral_operand(*cold);
  }
  if(aggregate(value.type()) || (!four && is_four_valued(value)))
    ctx.timing_gap(at, "aggregate or four-state sample");
  // IEEE 1800 16.5.1: evaluate the expression with each static variable
  // at its declaration default. Slang handles casts, selects and widths.
  // Keep the native zero history for zero defaults and warm-only samples.
  const auto frame = samples.frames.find(&call);
  if(
    four || samples.edge ||
    (!input.type->isFourState() && !cold &&
     (gated || frame == samples.frames.end() || frame->second < *depth)))
  {
    EvalContext eval(
      ASTContext(*current.names.scope, LookupLocation::max),
      EvalFlags::IsScript);
    eval.pushEmptyFrame();
    auto initial = [&](const ValueSymbol &symbol)
    {
      if(const auto *var = symbol.as_if<VariableSymbol>())
      {
        if(ctx.design.unavailable_defaults.contains(var))
          throw verilog_injection_unsupportedt{
            "nonconstant cold sample of " + std::string(var->name)};
        if(var->lifetime != VariableLifetime::Static)
          ctx.timing_gap(at, "automatic cold sample");
        if(const auto *init = var->getInitializer())
        {
          EvalContext constants(var->getParentScope()->asSymbol());
          auto result = init->eval(constants);
          if(!result || !constants.getAllDiagnostics().empty())
            ctx.timing_gap(at, "nonconstant cold sample");
          return result;
        }
      }
      return symbol.getType().getDefaultValue();
    };
    // A #1step clocking input aliases its bound expression, including
    // that expression's declaration defaults.
    const auto *source = &input;
    if(samples.edge)
      if(const auto *ref = input.as_if<ValueExpressionBase>();
         ref && ref->symbol.kind == SymbolKind::ClockVar)
        source = ref->symbol.getInitializer();
    source->visit(makeVisitor(
      [&](auto &, const NamedValueExpression &n)
      {
        if(
          n.symbol.kind != SymbolKind::Parameter &&
          n.symbol.kind != SymbolKind::EnumValue && !eval.findLocal(&n.symbol))
          eval.createLocal(&n.symbol, initial(n.symbol));
      }));
    const auto *hier = source->as_if<HierarchicalValueExpression>();
    const auto def = hier ? initial(hier->symbol) : source->eval(eval);
    // A declaration-default index may itself be X or out of bounds.
    // Slang reports that select even when it returns the typed default.
    const auto &diagnostics = eval.getAllDiagnostics();
    if(
      !def.isInteger() || std::any_of(
                            diagnostics.begin(),
                            diagnostics.end(),
                            [four](const Diagnostic &d)
                            {
                              return !four ||
                                     (d.code != diag::IndexValueInvalid &&
                                      d.code != diag::IndexOOB &&
                                      d.code != diag::RangeOOB);
                            }))
      ctx.timing_gap(at, "nonconstant cold sample");
    if(!four && def.integer().hasUnknown() && !cold)
      ctx.gap(
        at,
        samples.edge ? "unknown cold sample in binary mode"
                     : "nonconstant cold sample");
    if(four || samples.edge)
    {
      // The implicit common clock takes one sample every frame.
      exprt edge = samples.edge ? *samples.edge : true_exprt{};
      if(explicit_clock && samples.edge)
      {
        const auto &clock =
          call.arguments().back()->as<ClockingEventExpression>();
        edge = sampling_edge(clock.timingControl);
      }
      if(gated && has_effect(*args[2], false))
        ctx.gap(at, "effectful sample gate");
      auto gate = gated ? boolean(expression(*args[2]), four) : true_exprt{};
      auto result = node(
        ID_verilog_sample_history,
        past ? value.type() : bool_typet{},
        {edge,
         value,
         from_integer(*depth, integer_typet{}),
         gate,
         cold ? from_integer(0, value.type())
              : types.literal(def.integer(), value.type(), at)});
      result.set(ID_function, std::string(name));
      result.add_source_location() = location(ctx.sources, at);
      if(cold)
      {
        // A binary input and its X default have a known comparison.
        // Hide the placeholder until this domain has sampled once.
        auto valid = node(
          ID_verilog_sample_history,
          bool_typet{},
          {edge,
           true_exprt{},
           from_integer(1, integer_typet{}),
           true_exprt{},
           false_exprt{}});
        valid.set(ID_function, "$past");
        return if_exprt{valid, result, *cold};
      }
      return result;
    }
    if(def.integer() != 0)
    {
      auto previous = types.literal(def.integer(), value.type(), at);
      if(past)
        cold = previous;
      else if(name == "$stable")
        cold = equal_exprt{value, previous};
      else if(name == "$changed")
        cold = notequal_exprt{value, previous};
      else if(bool(def.integer()[0]))
        cold = name == "$rose" ? exprt{false_exprt{}}
                               : not_exprt{extractbit_exprt{value, 0}};
    }
  }
  if(unknown)
    cold = nondet_symbol_exprt{
      current.names.prefix + "::cold" + std::to_string(next_cold++),
      value.type()};
  if(rose)
    cold = boolean(value); // X to 1 is a rising edge on the first sample.
  verilog_function_callt result;
  result.function() = verilog_identifier_exprt{std::string(name)};
  // Native system function names carry only a base name before synthesis.
  result.function().remove(ID_type);
  result.type() = past ? value.type() : bool_typet{};
  result.arguments().push_back(std::move(value));
  if(present(1))
  {
    const auto &count = *args[1];
    auto n = expression(count);
    if(!n.is_constant())
    {
      if(n.type().id() != ID_signedbv && n.type().id() != ID_unsignedbv)
        ctx.gap(at, "sample depth type");
      n = from_integer(*depth, n.type());
    }
    result.arguments().push_back(std::move(n));
  }
  if(gated)
  {
    if(has_effect(*args[2], false))
      ctx.gap(at, "effectful sample gate");
    if(!present(1))
      result.arguments().push_back(from_integer(1, integer_typet{}));
    result.arguments().push_back(boolean(expression(*args[2])));
  }
  result.add_source_location() = location(ctx.sources, at);
  if(cold)
  {
    auto valid = result;
    valid.function() = verilog_identifier_exprt{"$past"};
    valid.function().remove(ID_type);
    valid.arguments().front() = true_exprt{};
    valid.type() = bool_typet{};
    return if_exprt{valid, result, *cold};
  }
  return result;
}

// Operator identity is shared by written templates and typed expressions.
// Operand conversion and the admissible subset belong to each caller.
irep_idt expr_lowerert::unary_id(UnaryOperator op)
{
  using U = UnaryOperator;
  static const std::map<U, irep_idt> ids = {
    {U::Preincrement, ID_preincrement},
    {U::Predecrement, ID_predecrement},
    {U::Postincrement, ID_postincrement},
    {U::Postdecrement, ID_postdecrement},
    {U::Plus, ID_unary_plus},
    {U::LogicalNot, ID_not},
    {U::Minus, ID_unary_minus},
    {U::BitwiseNot, ID_bitnot},
    {U::BitwiseAnd, ID_reduction_and},
    {U::BitwiseOr, ID_reduction_or},
    {U::BitwiseXor, ID_reduction_xor},
    {U::BitwiseNand, ID_reduction_nand},
    {U::BitwiseNor, ID_reduction_nor},
    {U::BitwiseXnor, ID_reduction_xnor}};
  const auto it = ids.find(op);
  return it == ids.end() ? ID_nil : it->second;
}

irep_idt expr_lowerert::binary_id(BinaryOperator op)
{
  using B = BinaryOperator;
  static const std::map<B, irep_idt> ids = {
    {B::Add, ID_plus},
    {B::Subtract, ID_minus},
    {B::Multiply, ID_mult},
    {B::Divide, ID_div},
    {B::Mod, ID_mod},
    {B::BinaryAnd, ID_bitand},
    {B::BinaryOr, ID_bitor},
    {B::BinaryXor, ID_bitxor},
    {B::BinaryXnor, ID_bitxnor},
    {B::Equality, ID_equal},
    {B::Inequality, ID_notequal},
    {B::CaseEquality, ID_verilog_case_equality},
    {B::CaseInequality, ID_verilog_case_inequality},
    {B::LessThan, ID_lt},
    {B::LessThanEqual, ID_le},
    {B::GreaterThan, ID_gt},
    {B::GreaterThanEqual, ID_ge},
    {B::LogicalAnd, ID_and},
    {B::LogicalOr, ID_or},
    {B::LogicalImplication, ID_verilog_implies},
    {B::LogicalEquivalence, ID_verilog_iff},
    {B::LogicalShiftLeft, ID_shl},
    {B::ArithmeticShiftLeft, ID_shl},
    {B::LogicalShiftRight, ID_lshr},
    {B::ArithmeticShiftRight, ID_ashr}};
  const auto it = ids.find(op);
  return it == ids.end() ? ID_nil : it->second;
}

// Slang has already propagated the common comparison width and sign to
// the operands, including each endpoint of a simple range (11.4.13).
exprt expr_lowerert::membership(
  const Expression &left,
  std::span<const Expression *const> items,
  CaseStatementCondition condition,
  const exprt *captured) const
{
  const auto at = left.sourceRange.start();
  if(!left.type->isIntegral() || (!captured && has_effect(left, false)))
    ctx.gap(at, "nonintegral or effectful membership operand");
  const auto width = left.type->getBitWidth();
  typet type = left.type->isSigned() ? typet{signedbv_typet{width}}
                                     : typet{unsignedbv_typet{width}};
  using C = CaseStatementCondition;
  const bool four = ctx.semantics.four_state;
  if(four)
    type = make_four_valued(type);
  const auto operand = [&](const Expression &e)
  {
    if(!e.type->isIntegral() || e.type->getBitWidth() != width)
      ctx.gap(e.sourceRange.start(), "membership operand type");
    auto value = integral_operand(expression(e));
    if(!four && is_four_valued(value))
      ctx.gap(e.sourceRange.start(), "four-state membership operand");
    return typecast_exprt::conditional_cast(value, type);
  };
  const auto lhs =
    captured
      ? typecast_exprt::conditional_cast(integral_operand(*captured), type)
      : operand(left);
  exprt::operandst matches;
  for(const auto *item : items)
  {
    const auto pos = item->sourceRange.start();
    if(has_effect(*item, false))
      ctx.gap(pos, "effectful membership item");
    const auto *range = item->as_if<ValueRangeExpression>();
    if(four && !range)
    {
      if(condition == C::Inside)
        matches.push_back(node(
          ID_verilog_wildcard_equality,
          verilog_unsignedbv_typet{1},
          {lhs, operand(*item)}));
      else
      {
        auto test = verilog_case_equality_exprt{lhs, operand(*item)};
        if(condition != C::Normal)
          test.set(
            ID_statement,
            condition == C::WildcardJustZ ? ID_verilog_casez
                                          : ID_verilog_casex);
        matches.push_back(std::move(test));
      }
      continue;
    }
    if(range)
    {
      if(range->rangeKind != ValueRangeKind::Simple)
        ctx.gap(pos, "inside tolerance range");
      if(four)
      {
        const verilog_unsignedbv_typet bit{1};
        matches.push_back(node(
          ID_and,
          bit,
          {node(ID_ge, bit, {lhs, operand(range->left())}),
           node(ID_le, bit, {lhs, operand(range->right())})}));
        continue;
      }
      matches.push_back(and_exprt{
        binary_relation_exprt{lhs, ID_ge, operand(range->left())},
        binary_relation_exprt{lhs, ID_le, operand(range->right())}});
      continue;
    }

    // Only RHS X/Z/? bits are wildcards. Inspect the elaborated constant
    // before the usual conversion to two-valued storage loses its mask.
    EvalContext context(current.names.scope->asSymbol());
    const auto value = item->eval(context);
    if(value.isInteger() && value.integer().hasUnknown())
    {
      auto bits = value.integer();
      // In casez an X must match an X, impossible on a binary selector.
      if(condition == C::WildcardJustZ && bits.countXs())
      {
        matches.push_back(false_exprt{});
        continue;
      }
      mp_integer mask = 0;
      for(unsigned i = bits.getBitWidth(); i > 0; --i)
        mask = mask * 2 + !bits[int(i - 1)].isUnknown();
      bits.flattenUnknowns();
      matches.push_back(equal_exprt{
        bitand_exprt{lhs, from_integer(mask, type)},
        types.literal(bits, type, pos)});
    }
    else
    {
      if(
        !value.isInteger() &&
        item->unwrapImplicitConversions().type->isFourState())
        ctx.gap(pos, "dynamic four-state wildcard pattern");
      matches.push_back(equal_exprt{lhs, operand(*item)});
    }
  }
  if(four && condition == C::Inside)
  {
    // Each match is one bit. A set member wins over an ambiguous item.
    if(matches.size() == 1)
      return matches.front();
    return node(ID_bitor, verilog_unsignedbv_typet{1}, std::move(matches));
  }
  return disjunction(matches);
}

static typet stream_type(uint64_t width, bool four)
{
  return four ? typet{verilog_unsignedbv_typet{width}}
              : typet{unsignedbv_typet{width}};
}

// A right-to-left stream reverses blocks, preserving the order within
// each block. The short block is last when packing and first when unpacking.
static exprt reorder_stream(
  exprt value,
  const StreamingConcatenationExpression &stream,
  bool unpack)
{
  const auto slice = stream.getSliceSize();
  const auto width = stream.getBitstreamWidth();
  if(!slice || slice >= width)
    return value;
  if(slice == 1)
    return bitreverse_exprt{std::move(value)};
  if(width % slice == 0)
    return bswap_exprt{std::move(value), slice};

  exprt::operandst parts;
  for(uint64_t offset = 0; offset < width;)
  {
    const auto size =
      unpack && offset == 0 ? width % slice : std::min(slice, width - offset);
    parts.push_back(extractbits_exprt{
      value, offset, stream_type(size, is_four_valued(value))});
    offset += size;
  }
  return concatenation_exprt{std::move(parts), value.type()};
}

// The outer stream distributes bits from the left. Each nested target
// then unpacks its own portion with its own slice size and remainder.
static exprt
unpack_stream(exprt value, const StreamingConcatenationExpression &stream)
{
  value = reorder_stream(std::move(value), stream, true);
  const auto parts = stream.streams();
  if(std::none_of(
       parts.begin(),
       parts.end(),
       [](const auto &part)
       { return part.operand->kind == ExpressionKind::Streaming; }))
    return value;

  auto offset = stream.getBitstreamWidth();
  exprt::operandst fields;
  for(const auto &part : parts)
  {
    const auto *nested =
      part.operand->as_if<StreamingConcatenationExpression>();
    const auto bits = nested ? nested->getBitstreamWidth()
                             : part.operand->type->getBitstreamWidth();
    offset -= bits;
    exprt field = extractbits_exprt{
      value, offset, stream_type(bits, is_four_valued(value))};
    if(nested)
      field = unpack_stream(std::move(field), *nested);
    fields.push_back(std::move(field));
  }
  return node(ID_concatenation, value.type(), std::move(fields));
}

exprt expr_lowerert::assignment_rhs(
  const AssignmentExpression &assignment,
  const typet &target) const
{
  const auto *stream =
    assignment.left().as_if<StreamingConcatenationExpression>();
  if(!stream)
    return assignment_value(assignment.right(), target);

  auto value = integral_operand(expression(assignment.right()));
  if(
    (!ctx.semantics.four_state && is_four_valued(value)) ||
    aggregate(value.type()))
    ctx.gap(assignment.sourceRange.start(), "nonintegral or four-state stream");
  // A shorter streaming target takes the leftmost bits of the source.
  const auto width = stream->getBitstreamWidth();
  const auto bits = numeric_cast_v<std::size_t>(verilog_bits(value.type()));
  if(bits < width)
    ctx.gap(assignment.sourceRange.start(), "short stream source");
  const auto type = stream_type(width, is_four_valued(value));
  if(bits > width)
    value = extractbits_exprt{std::move(value), bits - width, type};
  else
    value = typecast_exprt::conditional_cast(value, type);
  return unpack_stream(std::move(value), *stream);
}

static const AssignmentPatternExpressionBase *pattern(const Expression &e)
{
  if(const auto *simple = e.as_if<SimpleAssignmentPatternExpression>())
    return simple;
  if(const auto *named = e.as_if<StructuredAssignmentPatternExpression>())
    return named;
  return e.as_if<ReplicatedAssignmentPatternExpression>();
}

exprt expr_lowerert::constant(
  const ConstantValue &value,
  const typet &type,
  SourceLocation at,
  const Expression *init) const
{
  if(value.isString() && type.id() == ID_verilog_string)
    return constant_exprt{value.str(), type};
  if(value.isInteger())
  {
    const auto &bits = value.integer();
    if(aggregate(type))
      return typecast_exprt{
        types.literal(bits, unsignedbv_typet{bits.getBitWidth()}, at), type};
    return types.literal(bits, type, at);
  }
  const bool record = type.id() == ID_struct;
  if(
    !value.isUnpacked() ||
    (!record && type.get(ID_C_verilog_type) != ID_verilog_unpacked_array))
    ctx.gap(at, "noninteger parameter");

  // Slang stores positional values in declaration order, but expands
  // keyed array patterns from the lowest index, even for descending ranges.
  while(init)
  {
    init = &init->unwrapImplicitConversions();
    const auto *ref = init->as_if<NamedValueExpression>();
    const auto *source = ref ? ref->symbol.as_if<ParameterSymbol>() : nullptr;
    if(!source)
      break;
    init = source->getInitializer();
  }
  const auto *list = init ? pattern(*init) : nullptr;
  const bool reverse =
    !record && list &&
    list->kind == ExpressionKind::StructuredAssignmentPattern &&
    list->type->getFixedRange().isDescending();
  exprt::operandst entries;
  for(const auto &element : value.elements())
  {
    const auto i = entries.size();
    const auto &target = record ? to_struct_type(type).components()[i].type()
                                : to_verilog_array_type(type).element_type();
    const auto *item =
      list ? list->elements()[i % list->elements().size()] : nullptr;
    entries.push_back(constant(element, target, at, item));
  }
  if(reverse)
    std::reverse(entries.begin(), entries.end());
  return node(type.id(), type, std::move(entries));
}

// A multidimensional packed value is stored as a flat vector. Locate
// the element nearest the right bound, then select toward higher bits.
// Leave room for unsigned conversion, the displacement and scaling.
static exprt packed_start(
  exprt index,
  ConstantRange range,
  size_t stride,
  size_t count,
  bool up)
{
  const auto bits = numeric_cast_v<size_t>(verilog_bits(index));
  const typet wide =
    signedbv_typet{std::max<size_t>(bits, 32) + 2 + address_bits(stride + 1)};
  const typet type = is_four_valued(index) ? make_four_valued(wide) : wide;
  const auto number = [&](int64_t n)
  { return typecast_exprt::conditional_cast(from_integer(n, wide), type); };
  auto start = typecast_exprt::conditional_cast(index, type);
  const auto right = number(range.right);
  exprt pos = range.isDescending() ? minus_exprt{start, right}
                                   : minus_exprt{right, start};
  if(up != range.isDescending() && count > 1)
    pos = minus_exprt{pos, number(count - 1)};
  return mult_exprt{pos, number(stride)};
}

// Dynamic selects use the declared coordinates retained on the IR vector.
static bool
dynamic_select(const typet &src, ConstantRange range, const typet &index)
{
  return (src.id() == ID_unsignedbv || src.id() == ID_signedbv) &&
         to_verilog_vector_type(src).offset() == range.lower() &&
         src.get_bool(ID_C_increasing) == !range.isDescending() &&
         (index.id() == ID_bool || index.id() == ID_unsignedbv ||
          index.id() == ID_signedbv);
}

exprt expr_lowerert::match(const Pattern &pattern, const exprt &value) const
{
  const auto at = pattern.sourceRange.start();
  if(pattern.kind == PatternKind::Wildcard)
    return true_exprt{};
  if(const auto *var = pattern.as_if<VariablePattern>())
  {
    bindings.emplace_back(&var->variable, value);
    return true_exprt{};
  }
  if(const auto *constant = pattern.as_if<ConstantPattern>())
  {
    auto rhs = assignment_value(constant->expr, value.type());
    if(is_four_valued(rhs))
      ctx.gap(at, "four-state pattern constant");
    return equal_exprt{
      value, typecast_exprt::conditional_cast(rhs, value.type())};
  }
  if(const auto *tag = pattern.as_if<TaggedPattern>())
  {
    const auto &field = tag->member;
    const auto bits =
      types.tag_bits(field.getParentScope()->asSymbol().as<Type>());
    const auto width = numeric_cast_v<size_t>(verilog_bits(value.type()));
    exprt test = true_exprt{};
    if(bits)
    {
      const unsignedbv_typet t{bits};
      test = equal_exprt{
        extractbits_exprt{value, width - bits, t},
        from_integer(field.fieldIndex, t)};
    }
    if(!tag->valuePattern)
      return test;
    const auto member = types.type(field.getType(), at, &field);
    const auto size = numeric_cast_v<size_t>(verilog_bits(member));
    auto payload = extractbits_exprt{value, 0, unsignedbv_typet{size}};
    return and_exprt{
      test,
      match(
        *tag->valuePattern, typecast_exprt::conditional_cast(payload, member))};
  }
  if(const auto *structure = pattern.as_if<StructurePattern>())
  {
    exprt::operandst tests;
    for(const auto &part : structure->patterns)
    {
      const auto &component = to_struct_type(value.type())
                                .get_component(std::string(part.field->name));
      tests.push_back(match(*part.pattern, member_exprt{value, component}));
    }
    return conjunction(tests);
  }
  ctx.gap(at, "invalid match pattern");
}

// The result context sizes only the base (1800-2017 11.4.3, 11.8).
// The exponent keeps its own width and sign, even for an unsigned base.
exprt expr_lowerert::power(const BinaryExpression &b, const typet &target) const
{
  const auto at = b.sourceRange.start();
  if(!b.type->isIntegral() || has_effect(b, false, &ctx.design))
    ctx.gap(at, "nonintegral or effectful power");
  if(!ctx.semantics.four_state)
    ctx.recovery.widen(at, "binary operator Power");
  const auto width = b.type->getBitWidth();
  auto t =
    target.id() == ID_bool ? typet{unsignedbv_typet{1}} : integral_type(target);
  if(is_four_valued(t))
    t.id(t.id() == ID_verilog_signedbv ? ID_signedbv : ID_unsignedbv);
  const auto unknown = [&] {
    return constant_exprt{std::string(width, 'x'), make_four_valued(t)};
  };
  EvalContext eval(current.names.scope->asSymbol());
  if(const auto folded = b.eval(eval); folded.isInteger())
  {
    if(folded.integer().hasUnknown())
      return unknown();
    return typecast_exprt::conditional_cast(
      types.literal(folded.integer(), t, at), target);
  }

  // Test both complete operands before using binary arithmetic. Even
  // X**0 and 1**Z must produce X (1800-2017 Table 11-4).
  exprt::operandst unknowns;
  const auto numeric = [&](const Expression &operand) -> exprt
  {
    auto value = integral_operand(expression(operand));
    if(!is_four_valued(value))
      return value;
    if(!ctx.semantics.four_state)
      ctx.gap(
        at,
        &operand == &b.left() ? "four-state power base"
                              : "four-state power exponent");
    verilog_function_callt check;
    check.function() = verilog_identifier_exprt{"$isunknown"};
    check.function().remove(ID_type);
    check.type() = bool_typet{};
    check.arguments().push_back(value);
    unknowns.push_back(std::move(check));
    auto type = value.type();
    type.id(type.id() == ID_verilog_signedbv ? ID_signedbv : ID_unsignedbv);
    return typecast_exprt{value, type};
  };
  const auto finish = [&](exprt value) -> exprt
  {
    if(unknowns.empty())
      return typecast_exprt::conditional_cast(value, target);
    return if_exprt{
      disjunction(unknowns),
      unknown(),
      typecast_exprt::conditional_cast(value, make_four_valued(t))};
  };
  auto base = numeric(b.left());
  base = typecast_exprt::conditional_cast(base, t);
  const auto one = from_integer(1, t);
  const auto zero = from_integer(0, t);

  // Bound expansion to 255 base occurrences. A fixed negative exponent
  // only needs its parity, even when it exceeds the host integer width.
  const auto fixed = b.right().eval(eval);
  exprt result = one, odd, sign;
  if(fixed.isInteger())
  {
    const auto &n = fixed.integer();
    if(n.hasUnknown())
      return unknown();
    if(!n.isSigned() || !n.isNegative())
    {
      if(n.getActiveBits() > 8)
        ctx.gap(at, "power exponent above 255");
      return finish(node(
        ID_power, t, {base, from_integer(*n.as<unsigned>(), natural_typet{})}));
    }
    odd = from_integer(n.isOdd() ? 1 : 0, bool_typet{});
  }
  else
  {
    const auto bits =
      b.right().type->getBitWidth() - b.right().type->isSigned();
    if(bits > 8)
      ctx.gap(at, "power exponent wider than eight magnitude bits");
    auto exponent = numeric(b.right());
    if(exponent.type().id() == ID_bool)
      exponent = typecast_exprt{exponent, unsignedbv_typet{1}};

    auto factor = base;
    for(unsigned i = 0; i < bits; ++i)
    {
      auto term = if_exprt{extractbit_exprt{exponent, i}, factor, one};
      result = mult_exprt{std::move(result), std::move(term)};
      if(i + 1 < bits)
        factor = mult_exprt{factor, factor};
    }
    if(!b.right().type->isSigned())
      return finish(result);
    odd = extractbit_exprt{exponent, 0};
    sign = extractbit_exprt{exponent, bits};
  }

  // Negative integer powers truncate to zero except for +/-1. Zero to
  // a negative power produces X, retained until a two-state conversion.
  exprt reciprocal = if_exprt{equal_exprt{base, one}, one, zero};
  if(t.id() == ID_signedbv)
  {
    const auto minus_one = from_integer(-1, t);
    reciprocal = if_exprt{
      equal_exprt{base, minus_one},
      if_exprt{odd, minus_one, one},
      std::move(reciprocal)};
  }
  const auto four = make_four_valued(t);
  exprt negative = if_exprt{
    equal_exprt{base, zero},
    unknown(),
    typecast_exprt{std::move(reciprocal), four}};
  if(!fixed.isInteger())
    negative = if_exprt{
      std::move(sign),
      std::move(negative),
      typecast_exprt{std::move(result), four}};
  return unknowns.empty() ? negative : finish(negative);
}

exprt expr_lowerert::expression(const Expression &e, bool as_lvalue) const
{
  const auto at = e.sourceRange.start();
  if(!as_lvalue && ctx.design.clocks && ctx.design.clocks->data_use(e))
    ctx.gap(at, "clock gate contract does not support gated clock data use");
  if(const auto *choice = e.as_if<MinTypMaxExpression>();
     choice && !as_lvalue && e.type->isIntegral())
  {
    ctx.recovery.widen(at, "expression MinTypMax");
    return expression(choice->typ());
  }
  if(const auto *invocation = e.as_if<CallExpression>())
  {
    if(ctx.semantics.four_state && invocation->isSystemCall())
    {
      const auto name = invocation->getSubroutineName();
      if(
        name == "$isunknown" || name == "$countones" || name == "$onehot" ||
        name == "$onehot0" || array_query(name))
        return bit_vector_call(*invocation);
      if(
        name != "$signed" && name != "$unsigned" &&
        system_function(name) != system_functiont::sampled)
        ctx.gap(at, "system call with --four-state");
    }
    const auto function = invocation->isSystemCall()
                            ? system_function(invocation->getSubroutineName())
                            : system_functiont::unknown;
    if(function == system_functiont::enum_method)
    {
      ctx.recovery.widen(at, "enum method");
      return enum_method(*invocation);
    }
    if(function == system_functiont::bit_vector)
    {
      ctx.recovery.widen(at, "system or method call");
      return bit_vector_call(*invocation);
    }
    if(function == system_functiont::signedness_cast)
    {
      // A same-width signedness cast (1800-2017 11.7). Native rejects a
      // four-state operand.
      const auto args = invocation->arguments();
      if(args.size() != 1 || !args[0]->type->isIntegral())
        ctx.gap(at, "signedness cast operand");
      auto value = expression(*args[0]);
      if(!ctx.semantics.four_state && is_four_valued(value))
        ctx.gap(at, "four-state signedness cast");
      value = integral_operand(value);
      const auto t = integral_type(types.type(*e.type, at));
      if(verilog_bits(t) != verilog_bits(value.type()))
        ctx.gap(at, "signedness cast width");
      if(!ctx.semantics.four_state)
        ctx.recovery.widen(at, "system or method call");
      return typecast_exprt::conditional_cast(value, t);
    }
    // Outside concurrent assertions only individually proven guard calls
    // have a frame in the shared clock domain.
    if(
      (samples.edge || samples.active ||
       (samples.shared && samples.frames.contains(invocation))) &&
      invocation->isSystemCall())
    {
      if(invocation->getSubroutineName() == "$inferred_disable")
      {
        const auto *guard =
          ctx.compilation.getDefaultDisable(*current.names.scope);
        return guard ? boolean(expression(*guard)) : false_exprt{};
      }
      if(function != system_functiont::sampled)
        ctx.gap(at, "system or method call");
      return sampled_call(*invocation);
    }
    if(auto it = ctx.design.folded_calls.find(invocation);
       it != ctx.design.folded_calls.end())
      return constant(it->second, types.type(*e.type, at), at);
    return call(*invocation, false);
  }
  if(e.kind == ExpressionKind::LValueReference && current.compound_lhs)
    return expression(*current.compound_lhs);
  if(const auto *ref = e.as_if<ValueExpressionBase>())
  {
    if(const auto *input = ref->symbol.as_if<ClockVarSymbol>())
    {
      const auto &block =
        input->getParentScope()->asSymbol().as<ClockingBlockSymbol>();
      if(
        as_lvalue || input->direction != ArgumentDirection::In ||
        (samples.edge
           ? *samples.edge != sampling_edge(block.getEvent())
           : !samples.active ||
               !ctx.design.same_clock(
                 samples.active,
                 ctx.design.canonical(process_edge(block.getEvent())))))
        ctx.timing_gap(at, "clocking variable outside its sampling event");
      return expression(*input->getInitializer());
    }
    // A modport view has no storage. Follow the bound expression even for
    // writes so a renamed or selected member updates the original signal.
    if(const auto *port = ref->symbol.as_if<ModportPortSymbol>())
    {
      const auto *connection = port->getConnectionExpr();
      if(!connection || (as_lvalue && port->direction == ArgumentDirection::In))
        ctx.gap(at, "invalid modport access");
      return expression(*connection, as_lvalue);
    }
    if(ref->symbol.kind == SymbolKind::PatternVar)
    {
      for(auto it = bindings.rbegin(); it != bindings.rend(); ++it)
        if(it->first == &ref->symbol && !as_lvalue)
          return it->second;
      ctx.gap(at, "unbound or written pattern variable");
    }
    if(const auto it = procedure.iterators.find(&ref->symbol);
       it != procedure.iterators.end())
      return it->second;
    if(ref->symbol.kind == SymbolKind::LocalAssertionVar)
    {
      auto it = samples.locals.find(&ref->symbol);
      if(it == samples.locals.end())
        ctx.gap(at, "unbound assertion local");
      return it->second;
    }
    if(
      !as_lvalue && procedure.unwritten_locals.count(&ref->symbol) &&
      !procedure.covered_reads.count(ref))
    {
      if(procedure.subroutine)
        ctx.gap(at, "read before local assignment");
      if(!procedure.unevaluated_branch)
      {
        const auto site = procedure.process->location;
        if(ctx.semantics.multi_clock)
          ctx.gap(
            site,
            "incomplete sensitivity list in legacy always, missing signal '" +
              std::string(ref->symbol.name) + "'");
        ctx.recovery.widen(site, "legacy always treated as combinational");
        ctx.recovery.omissions.emplace(
          site,
          "incomplete sensitivity list in legacy always, missing signal '" +
            std::string(ref->symbol.name) + "'");
      }
    }
    if(const auto *param = ref->symbol.as_if<ParameterSymbol>();
       param && param->isFromGenvar())
    {
      signedbv_typet integer{32};
      integer.set(ID_C_verilog_type, ID_integer);
      return types.literal(param->getValue().integer(), integer, at);
    }
    const auto found = ctx.identifiers.find(&ref->symbol);
    if(found == ctx.identifiers.end())
      ctx.gap(at, "reference " + std::string(ref->symbol.name));
    if(as_lvalue)
      if(const auto *var = ref->symbol.as_if<VariableSymbol>();
         var && var->flags.has(VariableFlags::CheckerFreeVariable))
        ctx.gap(at, "assignment to checker free variable");
    if(as_lvalue)
      if(auto it = ctx.reset_targets.find(&ref->symbol);
         it != ctx.reset_targets.end())
      {
        const auto *writer = procedure.process;
        auto whole = it->second.find(std::nullopt);
        if(
          whole == it->second.end() || !writer || procedure.subroutine ||
          (writer != whole->second.owner &&
           (writer->procedureKind != ProceduralBlockKind::Initial ||
            ctx.design.timed_initials.contains(writer) ||
            writer->getParentScope()->getContainingInstance() !=
              ref->symbol.getParentScope()->getContainingInstance())))
          ctx.timing_gap(at, "outside write to async-reset variable");
        return ctx.symbols.lookup_ref(whole->second.backing).symbol_expr();
      }
    return ctx.symbols.lookup_ref(found->second).symbol_expr();
  }
  if(const auto *access = e.as_if<MemberAccessExpression>())
  {
    auto value = expression(access->value(), as_lvalue);
    if(
      ctx.semantics.four_state && access->value().type->isIntegral() &&
      access->member.kind == SymbolKind::Field)
    {
      const auto &field = access->member.as<FieldSymbol>();
      const auto low = field.bitOffset;
      const auto width = field.getType().getBitWidth();
      auto type = types.type(field.getType(), at, &field, false);
      // A two-state field of a mixed word consumes X/Z on a field read.
      const auto storage =
        is_four_valued(value) ? make_four_valued(type) : type;
      auto slice = node(
        ID_verilog_non_indexed_part_select,
        storage,
        {std::move(value),
         from_integer(low + width - 1, integer_typet{}),
         from_integer(low, integer_typet{})});
      return as_lvalue ? slice : typecast_exprt::conditional_cast(slice, type);
    }
    if(
      (value.type().id() != ID_struct && value.type().id() != ID_union) ||
      access->member.kind != SymbolKind::Field)
      ctx.gap(at, "non-field member");
    const auto &component = to_struct_union_type(value.type())
                              .get_component(std::string(access->member.name));
    if(component.is_nil())
      ctx.gap(at, "unknown aggregate field");
    return member_exprt{value, component};
  }
  if(const auto *stream = e.as_if<StreamingConcatenationExpression>())
  {
    if(!stream->isFixedSize() || !stream->getBitstreamWidth())
      ctx.gap(at, "variable or empty stream");
    exprt::operandst parts;
    for(const auto &part : stream->streams())
    {
      const auto &op = *part.operand;
      if(
        part.withExpr ||
        (!op.type->isIntegral() && op.kind != ExpressionKind::Streaming &&
         !op.type->isUnpackedArray()))
        ctx.gap(at, "unsupported stream operand");
      auto value = expression(op, as_lvalue);
      if(!ctx.semantics.four_state && is_four_valued(value))
        ctx.gap(at, "four-state stream operand");
      if(value.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
      {
        // Stream fixed arrays in declaration order for both reads and writes.
        const auto &array = to_verilog_array_type(value.type());
        if(aggregate(integral_type(array.element_type())))
          ctx.gap(at, "nonintegral stream element");
        for(mp_integer i = 0; i < array.size_int(); ++i)
        {
          auto item = unpacked_element(value, i);
          parts.push_back(as_lvalue ? item : integral_operand(item));
        }
      }
      else
        parts.push_back(as_lvalue ? value : integral_operand(value));
    }
    if(!ctx.semantics.four_state)
      ctx.recovery.widen(at, "expression Streaming");
    const bool four = std::any_of(
      parts.begin(),
      parts.end(),
      [](const exprt &part) { return is_four_valued(part); });
    auto packed = node(
      ID_concatenation,
      stream_type(stream->getBitstreamWidth(), four),
      std::move(parts));
    // A streaming lvalue stays in declaration order. Apply its inverse
    // permutation to the RHS once, before the ordinary concatenation write.
    if(as_lvalue)
      return packed;
    return reorder_stream(std::move(packed), *stream, false);
  }
  auto t = types.type(*e.type, at);
  if(const auto *tag = e.as_if<TaggedUnionExpression>())
  {
    const auto &field = tag->member.as<FieldSymbol>();
    const auto bits = types.tag_bits(*e.type);
    const auto width = numeric_cast_v<size_t>(verilog_bits(t));
    exprt::operandst parts;
    if(bits)
      parts.push_back(from_integer(field.fieldIndex, unsignedbv_typet{bits}));
    if(width > bits)
    {
      const unsignedbv_typet data{width - bits};
      exprt payload = from_integer(0, data);
      if(tag->valueExpr)
      {
        const auto member = types.type(field.getType(), at, &field);
        auto value = assignment_value(*tag->valueExpr, member);
        const auto size = numeric_cast_v<size_t>(verilog_bits(member));
        payload = typecast_exprt::conditional_cast(
          typecast_exprt::conditional_cast(value, unsignedbv_typet{size}),
          data);
      }
      parts.push_back(std::move(payload));
    }
    if(parts.size() == 1)
      return typecast_exprt::conditional_cast(parts.front(), t);
    return concatenation_exprt{std::move(parts), t};
  }
  // Slang supplies the exact vector width for constant patterns and
  // fill casts. Fold parameter replications here too, so reset images
  // such as {Stages{ResetValue}} retain both planes as a literal.
  const auto *p = pattern(e);
  const auto *cast = e.as_if<ConversionExpression>();
  if(
    !as_lvalue &&
    (t.id() == ID_unsignedbv || t.id() == ID_signedbv || is_four_valued(t)) &&
    (((p || (ctx.semantics.four_state && e.as_if<ReplicationExpression>())) &&
      !has_effect(e, false)) ||
     (cast && cast->conversionKind == ConversionKind::Explicit &&
      cast->operand().unwrapImplicitConversions().kind ==
        ExpressionKind::UnbasedUnsizedIntegerLiteral)))
  {
    EvalContext eval(current.names.scope->asSymbol());
    const auto value = e.eval(eval);
    if(
      value.isInteger() && (is_four_valued(t) || !value.hasUnknown()) &&
      eval.getAllDiagnostics().empty())
      return types.literal(value.integer(), t, at);
  }
  if(p)
  {
    const auto values = p->elements();
    const auto *rep = e.as_if<ReplicatedAssignmentPatternExpression>();
    const auto copies = rep ? integer_constant(rep->count()).value_or(0) : 1;
    if(ctx.semantics.four_state && e.type->isIntegral() && !as_lvalue)
    {
      const bool reverse =
        e.kind == ExpressionKind::StructuredAssignmentPattern &&
        !e.type->isStruct() && e.type->getFixedRange().isDescending();
      exprt::operandst parts;
      size_t width = 0;
      for(int64_t copy = 0; copy < copies; ++copy)
        for(const auto *item : values)
        {
          auto part = expression(*item);
          width += numeric_cast_v<size_t>(verilog_bits(part));
          parts.push_back(std::move(part));
        }
      if(width != e.type->getBitWidth())
        ctx.gap(at, "incomplete packed assignment pattern");
      if(reverse)
        std::reverse(parts.begin(), parts.end());
      return node(ID_concatenation, t, std::move(parts));
    }
    const bool record = t.id() == ID_struct;
    if(as_lvalue || (!record && t.id() != ID_array))
      ctx.gap(at, "assignment pattern type or target");
    const auto count =
      record ? to_struct_type(t).components().size()
             : numeric_cast_v<size_t>(to_verilog_array_type(t).size_int());
    if(values.empty() || copies * values.size() != count)
      ctx.gap(at, "incomplete assignment pattern");
    if((rep || !record) && !ctx.semantics.four_state)
      ctx.recovery.widen(at, "expression " + std::string(toString(e.kind)));
    // Slang expands keyed arrays in ascending index order. EBMC stores
    // unpacked elements from the declared left bound, as for positional lists.
    const bool reverse =
      !record && e.kind == ExpressionKind::StructuredAssignmentPattern &&
      !to_verilog_array_type(t).increasing();
    exprt::operandst entries;
    for(size_t i = 0; i < count; ++i)
    {
      const auto &type = record ? to_struct_type(t).components()[i].type()
                                : to_verilog_array_type(t).element_type();
      const auto index = reverse ? count - 1 - i : i % values.size();
      // Slang binds a replicated list just once, against the first
      // fields. A later field can have a different assignment width.
      const auto &item = *values[index];
      if(
        record && rep && i != index &&
        !same_layout(type, to_struct_type(t).components()[index].type()))
      {
        const auto &original = item.unwrapImplicitConversions();
        if(const auto *fill = original.as_if<UnbasedUnsizedIntegerLiteral>();
           fill && !aggregate(type) && !fill->getLiteralValue().isUnknown())
          entries.push_back(from_integer(
            !bool(fill->getLiteralValue()) ? 0
            : type.id() == ID_bool         ? 1
                                           : -1,
            type));
        else if(type.id() == ID_bool && original.type->getBitWidth() > 1)
          entries.push_back(
            assignment_bit(integral_operand(expression(original)), type));
        else
          entries.push_back(assignment_value(original, type));
      }
      else
        entries.push_back(assignment_value(item, type));
    }
    // Slang recursively expands type and default keys, including packed
    // dimensions nested in records. Packed storage starts at the right bound.
    if(!record && to_verilog_array_type(t).is_packed())
      std::reverse(entries.begin(), entries.end());
    return node(record ? ID_struct : ID_array, t, std::move(entries));
  }
  // In an integral context Slang packs the literal's bytes (11.10).
  // Runtime string variables still have no storage in the transition system.
  if(const auto *str = e.as_if<StringLiteral>(); str && e.type->isIntegral())
    return constant(str->getIntValue(), t, at);
  if(
    e.kind == ExpressionKind::IntegerLiteral ||
    e.kind == ExpressionKind::UnbasedUnsizedIntegerLiteral)
  {
    const auto &value = e.kind == ExpressionKind::IntegerLiteral
                          ? e.as<IntegerLiteral>().getValue()
                          : e.as<UnbasedUnsizedIntegerLiteral>().getValue();
    const auto text = e.syntax ? spelling(e) : std::string{};
    if(ctx.semantics.four_state || text.empty())
      return types.literal(value, t, at);
    auto result = convert_integral_literal(text);
    if(result.id() == ID_verilog_unbased_unsized_literal)
      result = to_verilog_unbased_unsized_literal_expr(result).with_context(
        value.getBitWidth());
    if(value.hasUnknown() && !is_four_valued(result))
      ctx.gap(at, "unknown literal conversion");
    set_literal_spelling(result, text);
    return result;
  }
  if(const auto *c = cast)
  {
    // Evaluate the complete conversion so slang applies the time scale,
    // rounding and destination width before any floating operand reaches RTL.
    if(!as_lvalue && c->type->isIntegral() && c->operand().type->isFloating())
    {
      EvalContext eval(current.names.scope->asSymbol());
      const auto value = c->eval(eval);
      if(!value.isInteger() || aggregate(t) || has_effect(*c, false))
        ctx.gap(at, "runtime or aggregate real conversion");
      ctx.recovery.widen(at, "constant real conversion");
      return types.literal(value.integer(), t, at);
    }
    auto value = expression(c->operand(), as_lvalue);
    if(!c->type->isFourState() && c->type->isIntegral())
      zero_unknown_result(value, ctx);
    if(c->conversionKind == ConversionKind::BitstreamCast)
    {
      const auto width = verilog_bits(t);
      if(width != verilog_bits(value.type()) || is_four_valued(value))
        ctx.gap(at, "variable-width or four-state bit-stream cast");
      ctx.recovery.widen(at, "bit-stream cast");
      auto bits = typecast_exprt::conditional_cast(
        bitstream_order(std::move(value)),
        unsignedbv_typet{numeric_cast_v<size_t>(width)});
      return bitstream_order(typecast_exprt::conditional_cast(bits, t));
    }
    if(c->conversionKind == ConversionKind::StreamingConcat)
    {
      if(!e.type->isIntegral())
        ctx.gap(at, "nonintegral streaming destination");
      // Stream padding is on the right, unlike integral extension.
      const auto width = e.type->getBitWidth();
      const auto bits = numeric_cast_v<size_t>(verilog_bits(value.type()));
      if(width > bits)
        value = concatenation_exprt{
          {value, from_integer(0, unsignedbv_typet{width - bits})},
          stream_type(width, is_four_valued(value))};
    }
    if(
      !ctx.semantics.four_state && is_four_valued(value) &&
      c->type->isFourState())
    {
      if(
        !c->isImplicit() || aggregate(t) ||
        t.get(ID_C_verilog_type) == ID_verilog_enum)
        ctx.gap(at, "four-state conversion");
      t = make_four_valued(t);
    }
    if(
      is_four_valued(value) && c->isImplicit() &&
      c->type->getBitWidth() > verilog_bits(value.type()) &&
      value.id() == ID_verilog_based_unsized_literal)
    {
      // An unsized based literal extends a leading X/Z beyond 32 bits.
      value = to_verilog_based_unsized_literal_expr(value).with_context(
        c->type->getBitWidth());
    }
    if(
      c->conversionKind == ConversionKind::Propagated &&
      c->type->getBitWidth() > verilog_bits(value.type()) &&
      (integral_type(value.type()).id() == ID_signedbv ||
       value.type().id() == ID_verilog_signedbv) &&
      (integral_type(t).id() == ID_unsignedbv ||
       t.id() == ID_verilog_unsignedbv))
    {
      // A propagated unsigned context zero-extends a signed arm, whereas
      // a direct assignment extends according to the RHS signedness.
      return typecast_exprt::conditional_cast(
        zero_extend_exprt{integral_operand(value), integral_type(t)}, t);
    }
    if(c->conversionKind == ConversionKind::Explicit && c->type->isIntegral())
    {
      // Flatten before repacking, even for arrays that differ only in
      // direction. A one-bit cast truncates instead of testing for nonzero.
      if(aggregate(value.type()))
        value = integral_operand(value);
      if(t.id() == ID_bool && verilog_bits(value.type()) > 1)
        return assignment_bit(std::move(value), t);
    }
    if(t.get(ID_C_verilog_type) == ID_verilog_enum)
    {
      if(c->conversionKind == ConversionKind::Explicit)
        return node(
          ID_verilog_explicit_type_cast,
          t,
          {typecast_exprt::conditional_cast(value, t)});
      if(!same_layout(value.type(), t))
        ctx.gap(at, "implicit enum conversion");
      return value;
    }
    if(
      c->conversionKind == ConversionKind::Explicit &&
      (t.id() == ID_struct || t.id() == ID_union))
      return node(
        ID_verilog_explicit_type_cast,
        t,
        {aggregate_conversion(std::move(value), t, at)});
    if(aggregate(t) || aggregate(value.type()))
      return aggregate_conversion(std::move(value), t, at);
    // A conversion to two-state storage consumes X before the driver
    // samples any remaining unknowns.
    if(!c->type->isFourState() && is_four_valued(value))
      return node(
        ID_verilog_explicit_type_cast,
        t,
        {typecast_exprt::conditional_cast(std::move(value), t)});
    return typecast_exprt::conditional_cast(std::move(value), t);
  }
  if(const auto *u = e.as_if<UnaryExpression>())
  {
    using U = UnaryOperator;
    auto value = expression(u->operand());
    if(is_four_valued(value))
    {
      const auto id = unary_id(u->op);
      if(!ctx.semantics.four_state || id == ID_nil || OpInfo::isLValue(u->op))
        ctx.gap(at, "four-state unary operator");
      return node(id, t, {std::move(value)});
    }
    if(u->op == U::Plus)
      return integral_operand(value);
    if(u->op == U::LogicalNot)
      return node(ID_not, bool_typet{}, {boolean(std::move(value))});
    if(u->op == U::BitwiseNot)
    {
      if(const auto kind = aggregate_kind(u->operand(), value))
        ctx.gap(at, "packed " + id2string(*kind) + " complement");
      if(value.type() == t)
      {
        const auto operand_type = value.type();
        return node(
          operand_type.id() == ID_bool ? ID_not : ID_bitnot,
          operand_type,
          {std::move(value)});
      }
    }
    value = integral_operand(value);
    t = integral_type(t);
    // A scalar negation or complement wraps around in one bit, as native
    // computes it: on one-bit vectors, keyed on the result and the operand.
    // (A complement of matching types returned above.)
    if(
      (u->op == U::Minus || u->op == U::BitwiseNot) &&
      (t.id() == ID_bool || value.type().id() == ID_bool))
    {
      const typet vector = t.id() == ID_bool ? typet{unsignedbv_typet{1}} : t;
      return typecast_exprt::conditional_cast(
        node(
          u->op == U::Minus ? ID_unary_minus : ID_bitnot,
          vector,
          {typecast_exprt::conditional_cast(value, vector)}),
        t);
    }
    if(u->op == U::Minus && t == value.type())
      t = value.type();
    const auto id = unary_id(u->op);
    if(id == ID_nil || OpInfo::isLValue(u->op))
      ctx.gap(at, "unary operator " + std::string(toString(u->op)));
    // A reduction takes a vector, also of a scalar.
    if(value.is_boolean())
      value = typecast_exprt{std::move(value), unsignedbv_typet{1}};
    return node(id, std::move(t), {std::move(value)});
  }
  if(const auto *inside = e.as_if<InsideExpression>())
  {
    if(inside->left().type->isString())
    {
      if(!has_effect(e, false))
        if(auto match = integer_constant(e))
          return from_integer(*match, t);
      ctx.gap(at, "nonconstant string membership");
    }
    if(!ctx.semantics.four_state && !ctx.semantics.multi_clock)
      ctx.recovery.widen(at, "expression Inside");
    auto match = membership(inside->left(), inside->rangeList());
    return ctx.semantics.four_state ? typecast_exprt::conditional_cast(match, t)
                                    : match;
  }
  if(const auto *b = e.as_if<BinaryExpression>())
  {
    using B = BinaryOperator;
    // Fold string comparisons before lowering either operand. Strings have
    // no runtime storage in the transition system.
    if(OpInfo::isComparison(b->op) && b->left().type->isString())
    {
      if(!has_effect(e, false))
        if(auto match = integer_constant(e))
          return from_integer(*match, t);
      ctx.gap(at, "nonconstant string comparison");
    }
    if(b->left().type->isTypeRefType() && b->right().type->isTypeRefType())
    {
      // Type matching is an elaboration-time operation, including the
      // nominal identity of enum types. Never compare the storage types.
      ctx.recovery.widen(at, "type comparison");
      if(auto match = integer_constant(e))
        return from_integer(*match, t);
      ctx.gap(at, "nonconstant type comparison");
    }
    if(b->op == B::WildcardEquality || b->op == B::WildcardInequality)
    {
      const auto *pattern = &b->right();
      if(!ctx.semantics.four_state)
        ctx.recovery.widen(
          at, "binary operator " + std::string(toString(b->op)));
      auto match = membership(b->left(), {&pattern, 1});
      if(ctx.semantics.four_state)
      {
        if(b->op == B::WildcardInequality)
          match.id(ID_verilog_wildcard_inequality);
        // A binary LHS gives a binary result, even for an X/Z pattern.
        return typecast_exprt::conditional_cast(match, t);
      }
      return b->op == B::WildcardEquality ? match : not_exprt{match};
    }
    if(b->op == B::Power)
      return power(*b, t);
    auto id = binary_id(b->op);
    if(id == ID_nil)
      ctx.gap(at, "binary operator " + std::string(toString(b->op)));
    auto lhs = expression(b->left());
    auto rhs = expression(b->right());
    // A shift distance is always unsigned (IEEE 1800-2017 11.4.10). The
    // solver would take a negative constant as zero.
    if(
      (id == ID_shl || id == ID_lshr || id == ID_ashr) &&
      rhs.type().id() == ID_signedbv)
      rhs = typecast_exprt{
        rhs, unsignedbv_typet{to_signedbv_type(rhs.type()).width()}};
    if(ctx.semantics.four_state && (id == ID_div || id == ID_mod))
    {
      // Even two binary operands can produce X. Coerce only the result.
      const auto word = make_four_valued(t);
      return node(
        id,
        word,
        {typecast_exprt::conditional_cast(lhs, word),
         typecast_exprt::conditional_cast(rhs, word)});
    }
    if(is_four_valued(lhs) || is_four_valued(rhs))
    {
      // A distance and a logical operand are self-determined. In particular
      // no bit of a wide distance may be discarded before the X/Z test.
      if(
        ctx.semantics.four_state &&
        (id == ID_and || id == ID_or || id == ID_verilog_implies ||
         id == ID_verilog_iff))
      {
        if(has_effect(e, false, &ctx.design, true))
          ctx.gap(at, "effectful logical operand");
        return node(
          id, verilog_unsignedbv_typet{1}, {std::move(lhs), std::move(rhs)});
      }
      if(
        ctx.semantics.four_state &&
        (id == ID_shl || id == ID_lshr || id == ID_ashr))
      {
        if(id == ID_ashr && !b->left().type->isSigned())
          id = ID_lshr;
        t = make_four_valued(t);
        if(rhs.is_boolean())
          rhs = typecast_exprt{std::move(rhs), unsignedbv_typet{1}};
        return node(
          id, t, {typecast_exprt::conditional_cast(lhs, t), std::move(rhs)});
      }
      // Slang has already aligned widths and signedness. Promote a
      // remaining two-state operand with a zero unknown mask.
      const auto four = is_four_valued(lhs) ? lhs.type() : rhs.type();
      if(
        verilog_bits(lhs.type()) != verilog_bits(rhs.type()) ||
        aggregate(lhs.type()) || aggregate(rhs.type()))
        ctx.gap(at, "four-state comparison type");
      lhs = typecast_exprt::conditional_cast(lhs, four);
      rhs = typecast_exprt::conditional_cast(rhs, four);
      if(id == ID_equal || id == ID_notequal)
        return node(
          id == ID_equal ? ID_verilog_logical_equality
                         : ID_verilog_logical_inequality,
          verilog_unsignedbv_typet{1},
          {std::move(lhs), std::move(rhs)});
      if(id != ID_verilog_case_equality && id != ID_verilog_case_inequality)
      {
        if(!ctx.semantics.four_state)
          ctx.gap(at, "four-state binary operator");
        return node(id, t, {std::move(lhs), std::move(rhs)});
      }
      return node(id, bool_typet{}, {std::move(lhs), std::move(rhs)});
    }
    if(id == ID_ashr && !b->left().type->isSigned())
      id = ID_lshr;
    if(id == ID_verilog_iff)
      return equal_exprt{boolean(std::move(lhs)), boolean(std::move(rhs))};
    if(id == ID_and || id == ID_or || id == ID_verilog_implies)
    {
      lhs = boolean(std::move(lhs));
      rhs = boolean(std::move(rhs));
      auto result = node(id, bool_typet{}, {std::move(lhs), std::move(rhs)});
      // Scalar bitwise & and | also use ID_and and ID_or.
      set_short_circuit(result);
      return result;
    }
    const bool equality = id == ID_equal || id == ID_notequal ||
                          id == ID_verilog_case_equality ||
                          id == ID_verilog_case_inequality;
    if(
      equality && aggregate(lhs.type()) && lhs.type() == rhs.type() &&
      !same_layout(lhs.type(), rhs.type()))
      ctx.gap(at, "array kind or direction comparison");
    if(!equality || lhs.type() != rhs.type())
    {
      lhs = integral_operand(lhs);
      rhs = integral_operand(rhs);
      t = integral_type(t);
    }
    // Slang treats a scalar and a one-bit packed element as equivalent.
    // EBMC equality needs both operands in the same representation.
    if(equality && lhs.type() != rhs.type())
    {
      if(lhs.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
        rhs = aggregate_conversion(std::move(rhs), lhs.type(), at);
      else if(
        b->left().type->getBitWidth() == 1 &&
        b->right().type->getBitWidth() == 1)
      {
        lhs = typecast_exprt::conditional_cast(lhs, unsignedbv_typet{1});
        rhs = typecast_exprt::conditional_cast(rhs, unsignedbv_typet{1});
      }
      else
        ctx.gap(at, "incompatible equality operands");
    }
    if(
      id == ID_equal || id == ID_notequal || id == ID_lt || id == ID_le ||
      id == ID_gt || id == ID_ge)
      t = bool_typet{};
    // Slang makes integral division and remainder four-state because a
    // zero divisor produces X (IEEE 1800-2017 11.4.3). Mark the arithmetic
    // node itself, including when a scalar result needs a final cast.
    const auto binary = [&](const typet &type, exprt left, exprt right)
    {
      auto result = node(id, type, {std::move(left), std::move(right)});
      if((id == ID_div || id == ID_mod) && e.type->isFourState())
        set_free_x_read(result);
      return result;
    };
    // Scalar arithmetic, shifts and bitwise operators wrap around in one
    // bit. When the result or an operand is a scalar, compute them
    // as native does, on one-bit vectors, and give the result its type. An
    // and/or/xor of scalars to a scalar stays a Boolean operator. A scalar
    // shift distance is a one-bit vector; any other distance keeps its type.
    const bool shift = id == ID_shl || id == ID_lshr || id == ID_ashr;
    const bool logic = id == ID_bitand || id == ID_bitor || id == ID_bitxor;
    const bool lhs_bool = lhs.type().id() == ID_bool;
    const bool rhs_bool = rhs.type().id() == ID_bool;
    const bool t_bool = t.id() == ID_bool;
    if(
      (id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div ||
       id == ID_mod || id == ID_bitxnor || shift ||
       (logic && !(lhs_bool && rhs_bool && t_bool))) &&
      (lhs_bool || rhs_bool || t_bool))
    {
      const typet vector = t_bool ? typet{unsignedbv_typet{1}} : t;
      const typet distance = !shift   ? vector
                             : rhs_bool ? typet{unsignedbv_typet{1}}
                                        : rhs.type();
      return typecast_exprt::conditional_cast(
        binary(
          vector,
          typecast_exprt::conditional_cast(lhs, vector),
          typecast_exprt::conditional_cast(rhs, distance)),
        t);
    }
    // CBMC has no ordered comparison of Booleans (it would compare a fresh
    // literal): compare a scalar as a one-bit vector.
    if(
      (id == ID_lt || id == ID_le || id == ID_gt || id == ID_ge) &&
      (lhs.type().id() == ID_bool || rhs.type().id() == ID_bool))
    {
      typet vector = unsignedbv_typet{1};
      if(lhs.type().id() != ID_bool)
        vector = lhs.type();
      else if(rhs.type().id() != ID_bool)
        vector = rhs.type();
      lhs = typecast_exprt::conditional_cast(lhs, vector);
      rhs = typecast_exprt::conditional_cast(rhs, vector);
    }
    const auto bitwise = id == ID_bitand   ? ID_and
                         : id == ID_bitor  ? ID_or
                         : id == ID_bitxor ? ID_xor
                                           : irep_idt{};
    if(!bitwise.empty())
    {
      if(lhs.type().id() == ID_bool && rhs.type().id() == ID_bool)
      {
        const auto operand_type = lhs.type();
        return node(bitwise, operand_type, {std::move(lhs), std::move(rhs)});
      }
      // Native applies the comparison width to the scalar result.
      const auto *l = extended_scalar(b->left(), lhs);
      const auto *r = extended_scalar(b->right(), rhs);
      if(l && r && lhs.type() == t && rhs.type() == t)
        return typecast_exprt{node(bitwise, l->type(), {*l, *r}), t};
    }
    if(
      lhs.type() == t &&
      (id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div ||
       id == ID_mod || id == ID_bitand || id == ID_bitor || id == ID_bitxor ||
       id == ID_bitxnor || id == ID_shl || id == ID_lshr || id == ID_ashr))
      t = lhs.type();
    return binary(t, std::move(lhs), std::move(rhs));
  }
  if(const auto *c = e.as_if<ConditionalExpression>())
  {
    if(c->conditions.size() != 1 || c->conditions.front().pattern)
    {
      const auto entry = bindings.size();
      auto restore = ScopeGuard([&] { bindings.resize(entry); });
      auto test = matches(c->conditions);
      auto yes = assignment_value(c->left(), t);
      auto no = assignment_value(c->right(), t);
      return if_exprt{
        test,
        typecast_exprt::conditional_cast(yes, t),
        typecast_exprt::conditional_cast(no, t)};
    }
    if(t.id() == ID_struct && !t.get_bool(ID_packed))
    {
      auto left = expression(c->left());
      auto right = expression(c->right());
      if(same_layout(t, left.type()) && same_layout(t, right.type()))
        return if_exprt{
          boolean(expression(*c->conditions.front().expr)), left, right};
      ctx.gap(at, "unpacked aggregate conditional");
    }
    if(t.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      const auto &test = *c->conditions.front().expr;
      if(!has_effect(test, false))
        if(const auto selected = integer_constant(test, true))
          return assignment_value(*selected ? c->left() : c->right(), t);
      ctx.gap(at, "unpacked aggregate conditional");
    }
    t = integral_type(t);
    auto &condition = *c->conditions.front().expr;
    // Preserve a selected X/Z arm as part of the driver expression.
    const bool enum_result = t.get(ID_C_verilog_type) == ID_verilog_enum;
    if(ctx.semantics.four_state && has_effect(e, false, &ctx.design, true))
      ctx.gap(at, "effectful conditional operand");
    if(
      const auto selected = ctx.semantics.four_state
                              ? std::nullopt
                              : integer_constant(condition, true);
      selected && !procedure.subroutine && !enum_result)
    {
      auto value =
        integral_operand(expression(*selected ? c->left() : c->right()));
      if(!is_four_valued(value))
        return typecast_exprt::conditional_cast(value, t);
    }
    auto test = expression(condition);
    auto yes = integral_operand(expression(c->left()));
    auto no = integral_operand(expression(c->right()));
    if(!is_four_valued(test))
      test = boolean(std::move(test));
    if(is_four_valued(test) || is_four_valued(yes) || is_four_valued(no))
    {
      if((enum_result && !ctx.semantics.four_state) || aggregate(t))
        ctx.gap(at, "four-state conditional result");
      t = make_four_valued(t);
      const auto arm = [&](const Expression &source, const exprt &value)
      {
        const auto *scalar = extended_scalar(source, value);
        return typecast_exprt::conditional_cast(scalar ? *scalar : value, t);
      };
      auto result = node(
        ID_if, t, {std::move(test), arm(c->left(), yes), arm(c->right(), no)});
      if(enum_result)
        return typecast_exprt::conditional_cast(
          result, types.type(*e.type, at));
      return result;
    }
    // Slang matches a scalar arm with a one-bit vector arm and keeps the type
    // of the first: give each arm the result type.
    yes = typecast_exprt::conditional_cast(yes, t);
    no = typecast_exprt::conditional_cast(no, t);
    auto result = if_exprt{std::move(test), std::move(yes), std::move(no)};
    result.type() = !enum_result && result.true_case().type() == t
                      ? result.true_case().type()
                      : t;
    return result;
  }
  if(const auto *c = e.as_if<ConcatenationExpression>())
  {
    exprt::operandst parts;
    bool four_state = false;
    for(const auto *operand : c->operands())
    {
      // 1800-2017 11.4.12.1: a zero replication inside a concatenation
      // contributes no bits (slang types it void). slang rejects a
      // concatenation without other operands, so some part remains.
      if(operand->type->isVoid())
      {
        // slang still evaluates the replicated operand: keep its effects.
        if(has_effect(*operand, false))
          ctx.gap(
            operand->sourceRange.start(), "side effect in a zero replication");
        if(!ctx.semantics.four_state)
          ctx.recovery.widen(operand->sourceRange.start(), "type void");
        continue;
      }
      // Concatenation operands are self-determined. Complement a packed
      // array at its own width, in the same order as the other operands.
      const auto *unary = operand->as_if<UnaryExpression>();
      const bool complement =
        unary && unary->op == UnaryOperator::BitwiseNot &&
        !ctx.semantics.four_state && unary->operand().type->isPackedArray() &&
        unary->operand().type->getArrayElementType()->isPackedArray();
      auto part = integral_operand(
        expression(complement ? unary->operand() : *operand, as_lvalue));
      if(complement)
        part = bitnot_exprt{part};
      if(
        part.id() == ID_verilog_based_unsized_literal ||
        part.id() == ID_verilog_unbased_unsized_literal)
        ctx.gap(at, "unsized concatenation operand");
      four_state |= is_four_valued(part);
      if(
        part.type().id() == ID_signedbv ||
        part.type().id() == ID_verilog_signedbv)
      {
        const auto width =
          numeric_cast_v<std::size_t>(verilog_bits(part.type()));
        typet unsigned_type = unsignedbv_typet{width};
        if(is_four_valued(part))
          unsigned_type = verilog_unsignedbv_typet{width};
        part = typecast_exprt{std::move(part), unsigned_type};
      }
      parts.push_back(std::move(part));
    }
    if(four_state)
    {
      for(auto &part : parts)
      {
        const auto width =
          numeric_cast_v<std::size_t>(verilog_bits(part.type()));
        part = typecast_exprt::conditional_cast(
          part, verilog_unsignedbv_typet{width});
      }
      return node(
        ID_concatenation,
        verilog_unsignedbv_typet{e.type->getBitWidth()},
        std::move(parts));
    }
    return node(
      ID_concatenation,
      unsignedbv_typet{e.type->getBitWidth()},
      std::move(parts));
  }
  if(const auto *rep = e.as_if<ReplicationExpression>())
  {
    const auto count = integer_constant(rep->count());
    if(!count || *count <= 0 || as_lvalue)
      ctx.gap(at, "replication count or target");
    auto value = expression(rep->concat());
    if(value.id() == ID_concatenation && value.operands().size() == 1)
      value = exprt{value.operands().front()};
    t = unsignedbv_typet{e.type->getBitWidth()};
    if(is_four_valued(value))
      t = make_four_valued(t);
    return node(
      ID_replication,
      t,
      {from_integer(*count, natural_typet{}), std::move(value)});
  }
  if(const auto *s = e.as_if<ElementSelectExpression>())
  {
    if(as_lvalue && s->value().as_if<NamedValueExpression>())
      if(auto it = ctx.reset_targets.find(s->value().getSymbolReference());
         it != ctx.reset_targets.end() && !it->second.contains(std::nullopt))
      {
        auto lane = it->second.find(integer_constant(s->selector()));
        if(
          lane == it->second.end() || procedure.subroutine ||
          has_effect(s->selector(), false, &ctx.design) ||
          lane->second.owner != procedure.process)
          ctx.timing_gap(at, "outside write to async-reset element");
        return ctx.symbols.lookup_ref(lane->second.backing).symbol_expr();
      }
    auto src = expression(s->value(), as_lvalue);
    if(!ctx.semantics.four_state && is_four_valued(src))
      ctx.gap(at, "four-state bit select");
    if(src.type().id() == ID_struct || src.type().id() == ID_union)
    {
      if(!src.type().get_bool(ID_packed))
        ctx.gap(at, "direct aggregate bit select");
      ctx.recovery.widen(at, "packed record select");
      src = integral_operand(src);
    }
    auto index = integer_constant(s->selector(), ctx.semantics.four_state);
    // Use the guarded select for an invalid packed index, too. Keep the
    // original width and sign until the bounds check.
    if(ctx.semantics.four_state && index && src.type().id() != ID_array)
    {
      const auto range = s->value().type->getFixedRange();
      if(*index < range.lower() || *index > range.upper())
        index.reset();
    }
    auto selector = ctx.semantics.four_state && index
                      ? exprt{from_integer(*index, integer_typet{})}
                      : expression(s->selector());
    if(!ctx.semantics.four_state && is_four_valued(selector))
      ctx.gap(at, "four-state select index");
    if(
      ctx.semantics.four_state && src.type().id() != ID_array &&
      s->value().type->getArrayElementType() &&
      !s->value().type->getArrayElementType()->isScalar())
    {
      const auto range = s->value().type->getFixedRange();
      const auto width = e.type->getBitWidth();
      if(!index)
        return node(
          ID_verilog_indexed_part_select_plus,
          t,
          {std::move(src),
           packed_start(selector, range, width, 1, true),
           from_integer(width, integer_typet{})});
      check_index(s->value(), *index, at);
      const auto low = (range.isDescending() ? *index - range.lower()
                                             : range.upper() - *index) *
                       width;
      return node(
        ID_verilog_non_indexed_part_select,
        t,
        {std::move(src),
         from_integer(low + width - 1, integer_typet{}),
         from_integer(low, integer_typet{})});
    }
    if(src.type().id() == ID_array)
    {
      const auto &array = to_verilog_array_type(src.type());
      if(array.is_packed() && index)
        check_index(s->value(), *index, at);
      auto element = array.element_type();
      auto selected = node(
        ID_verilog_bit_select, element, {std::move(src), std::move(selector)});
      if(
        !ctx.semantics.four_state && !index && !as_lvalue &&
        e.type->isFourState())
        set_free_x_read(selected);
      // A packed select can be unsigned even when storage is signed.
      if(
        !as_lvalue && !e.type->isSigned() &&
        packed_base(element).id() == ID_signedbv)
      {
        packed_base(element).id(ID_unsignedbv);
        return typecast_exprt{std::move(selected), element};
      }
      return selected;
    }
    if(types.type(*s->value().type, at).id() == ID_array)
      ctx.gap(at, "element select on a flattened array expression");
    const auto range = s->value().type->getFixedRange();
    if(!ctx.semantics.four_state && !index && !procedure.loop_depth)
    {
      if(
        (as_lvalue && !procedure.process && !procedure.subroutine) ||
        !dynamic_select(src.type(), range, selector.type()))
        ctx.gap(at, "nonconstant bit select");
      ctx.recovery.widen(at, "nonconstant bit select");
    }
    if(index && (*index < range.lower() || *index > range.upper()))
    {
      if(!procedure.unevaluated_branch || as_lvalue)
        ctx.gap(at, "constant out-of-range select");
      // Native type checking replaces the invalid read in a dead
      // branch without issuing a diagnostic.
      return s->value().type->isFourState()
               ? exprt{constant_exprt{"x", verilog_unsignedbv_typet{1}}}
               : exprt{false_exprt{}};
    }
    const typet element = is_four_valued(src)
                            ? typet{verilog_unsignedbv_typet{1}}
                            : typet{bool_typet{}};
    auto selected = node(
      ID_verilog_bit_select, element, {std::move(src), std::move(selector)});
    if(
      !ctx.semantics.four_state && !index && !as_lvalue &&
      e.type->isFourState())
      set_free_x_read(selected);
    return selected;
  }
  if(const auto *s = e.as_if<RangeSelectExpression>())
  {
    const auto kind = s->getSelectionKind();
    auto id = kind == RangeSelectionKind::Simple
                ? ID_verilog_non_indexed_part_select
              : kind == RangeSelectionKind::IndexedUp
                ? ID_verilog_indexed_part_select_plus
                : ID_verilog_indexed_part_select_minus;
    auto src = expression(s->value(), as_lvalue);
    if(!ctx.semantics.four_state && is_four_valued(src))
      ctx.gap(at, "four-state part select");
    if(src.type().id() == ID_struct || src.type().id() == ID_union)
    {
      if(!src.type().get_bool(ID_packed))
        ctx.gap(at, "direct aggregate part select");
      ctx.recovery.widen(at, "packed record select");
      src = integral_operand(src);
    }
    auto right = part_select_bound(s->right());
    if(src.type().id() == ID_array)
    {
      if(ctx.semantics.four_state)
      {
        if(to_verilog_array_type(src.type()).is_packed())
          ctx.gap(at, "packed array slice with --four-state");
        if(kind != RangeSelectionKind::Simple && !integer_constant(s->left()))
          return node(
            id,
            t,
            {std::move(src),
             expression(s->left()),
             from_integer(right, integer_typet{})});
      }
      auto left = part_select_bound(s->left());
      check_index(s->value(), left, at);
      const auto &array = to_verilog_array_type(src.type());
      int64_t low, width;
      if(kind == RangeSelectionKind::Simple)
      {
        check_index(s->value(), right, at);
        if(left < right)
          std::swap(left, right);
        low = right;
        width = left - right + 1;
      }
      else
      {
        const auto range = s->value().type->getFixedRange();
        const bool up = kind == RangeSelectionKind::IndexedUp;
        if(
          right <= 0 ||
          right - 1 > (up ? range.upper() - left : left - range.lower()))
          ctx.gap(at, "out-of-range array slice");
        low = up ? left : left - right + 1;
        width = right;
      }
      verilog_array_typet slice{
        array.get(ID_C_verilog_type),
        array.element_type(),
        width,
        low,
        array.increasing()};
      if(
        array.is_packed() && !as_lvalue && !e.type->isSigned() &&
        packed_base(slice.element_type()).id() == ID_signedbv)
        packed_base(slice.element_type()).id(ID_unsignedbv);
      return node(
        id,
        std::move(slice),
        {std::move(src),
         from_integer(left, integer_typet{}),
         from_integer(right, integer_typet{})});
    }
    if(types.type(*s->value().type, at).id() == ID_array)
      ctx.gap(at, "slice of a flattened array expression");
    exprt left;
    if(kind == RangeSelectionKind::Simple)
    {
      auto bound = part_select_bound(s->left());
      check_index(s->value(), bound, at);
      check_index(s->value(), right, at);
      if(bound < right)
        std::swap(bound, right);
      left = from_integer(bound, integer_typet{});
    }
    else
    {
      if(right <= 0)
        ctx.gap(at, "nonpositive indexed part-select width");
      const auto range = s->value().type->getFixedRange();
      if(const auto base = integer_constant(s->left()))
      {
        check_index(s->value(), *base, at);
        if(
          kind == RangeSelectionKind::IndexedUp
            ? right - 1 > range.upper() - *base
            : right - 1 > *base - range.lower())
          ctx.gap(at, "constant out-of-range indexed part select");
        if(ctx.semantics.four_state)
        {
          // Normalize a fixed indexed range to the same high/low
          // coordinates as a simple selection, for both reads and writes.
          const auto low =
            kind == RangeSelectionKind::IndexedUp ? *base : *base - right + 1;
          id = ID_verilog_non_indexed_part_select;
          left = from_integer(low + right - 1, integer_typet{});
          right = low;
        }
        else
        {
          left = expression(s->left());
          if(!left.is_constant())
            left = from_integer(*base, integer_typet{});
        }
      }
      else if(ctx.semantics.four_state)
        left = expression(s->left());
      else
      {
        left = expression(s->left());
        if(!dynamic_select(src.type(), range, left.type()))
          ctx.gap(at, "indexed part-select base or layout");
        // The shared indexed select widens the base before offset arithmetic
        // and clips reads and writes to the overlapping bits.
        if(left.type().id() == ID_bool)
          left = typecast_exprt{std::move(left), unsignedbv_typet{1}};
        // Bounded loop indices are substituted by the RTL unroller in
        // event mode just as for single-bit selects.
        if(!ctx.semantics.multi_clock || !procedure.loop_depth)
          ctx.recovery.widen(at, "nonconstant or oversized part-select bound");
      }
    }
    if(
      ctx.semantics.four_state && s->value().type->getArrayElementType() &&
      !s->value().type->getArrayElementType()->isScalar())
    {
      const auto range = s->value().type->getFixedRange();
      const auto stride = s->value().type->getArrayElementType()->getBitWidth();
      const auto width = e.type->getBitWidth();
      if(id == ID_verilog_non_indexed_part_select)
      {
        right = range.isDescending()
                  ? (right - range.lower()) * stride
                  : (range.upper() - right + 1) * stride - width;
        left = from_integer(right + width - 1, integer_typet{});
      }
      else
      {
        left = packed_start(
          left, range, stride, right, kind == RangeSelectionKind::IndexedUp);
        id = ID_verilog_indexed_part_select_plus;
        right = width;
      }
    }
    typet result = unsignedbv_typet{e.type->getBitWidth()};
    if(is_four_valued(src))
      result = verilog_unsignedbv_typet{e.type->getBitWidth()};
    if(kind != RangeSelectionKind::Simple && s->value().type->isFourState())
      result.set(ID_C_verilog_vector_type, ID_verilog_logic);
    const bool local = src.id() == ID_sva_local;
    auto select = node(
      id,
      std::move(result),
      {std::move(src), std::move(left), from_integer(right, integer_typet{})});
    if(
      !ctx.semantics.four_state && !as_lvalue &&
      kind != RangeSelectionKind::Simple &&
      !select.operands()[1].is_constant() && e.type->isFourState())
      set_free_x_read(select);
    if(local && kind != RangeSelectionKind::Simple)
    {
      // Indexed writes must keep the coordinate system of the local.
      const auto range = s->value().type->getFixedRange();
      if(range.lower() != 0)
        select.set(ID_C_offset, std::to_string(range.lower()));
      if(range.left < range.right)
        select.set(ID_C_increasing, true);
    }
    return select;
  }
  ctx.gap(at, "expression " + std::string(toString(e.kind)));
}

exprt expr_lowerert::assignment_value(
  const Expression &source,
  const typet &target) const
{
  // A typed pattern binds its elements to the prefix type. Equal packed
  // widths can hide a different field layout at assignment.
  if(
    target.id() == ID_struct && pattern(source) &&
    !same_layout(types.type(*source.type, source.sourceRange.start()), target))
    ctx.gap(
      source.sourceRange.start(),
      "struct assignment pattern layout conversion");
  // A one-bit assignment takes the low bit. A Boolean expression in a
  // condition instead tests whether any bit is set.
  if(target.id() == ID_bool)
  {
    const auto *conversion = source.as_if<ConversionExpression>();
    if(
      conversion && conversion->isImplicit() &&
      !conversion->operand().type->isFloating() &&
      conversion->operand().type->getBitWidth() > 1)
    {
      auto value = integral_operand(expression(conversion->operand()));
      if(!conversion->type->isFourState())
        zero_unknown_result(value, ctx);
      return assignment_bit(std::move(value), target);
    }
  }
  auto rhs = expression(source);
  // A direct assignment sizes the original four-state literal once.
  if(const auto *conversion = source.as_if<ConversionExpression>();
     conversion && conversion->isImplicit() && rhs.id() == ID_typecast &&
     is_four_valued(rhs) &&
     (target.id() == ID_signedbv || target.id() == ID_unsignedbv) &&
     target.get(ID_C_verilog_type) != ID_verilog_enum &&
     make_four_valued(target) == rhs.type() &&
     source.unwrapImplicitConversions().kind == ExpressionKind::IntegerLiteral)
  {
    const auto &operand = to_typecast_expr(rhs).op();
    // Keep the signed widening. Once it reaches the target width, the
    // assignment itself performs the final unsigned reinterpretation.
    if(
      (conversion->operand().kind == ExpressionKind::IntegerLiteral &&
       operand.type().id() == rhs.type().id()) ||
      (target.id() == ID_unsignedbv &&
       operand.type().id() == ID_verilog_signedbv &&
       verilog_bits(operand.type()) == verilog_bits(target)))
      return typecast_exprt{operand, target};
  }
  if(
    target.get(ID_C_verilog_type) == ID_verilog_enum &&
    !same_layout(rhs.type(), target) &&
    // A bit-based enum field in a mixed packed word has four-state storage.
    !(ctx.semantics.four_state &&
      same_layout(make_four_valued(rhs.type()), target)))
    ctx.gap(
      source.sourceRange.start(), "assignment between distinct enum types");
  if(aggregate(target) || aggregate(rhs.type()))
    return aggregate_conversion(
      std::move(rhs), target, source.sourceRange.start());
  // A context widens both self-determined operands of these Verilog
  // operations. Keep the annotations of that assignment context.
  if(
    rhs.type() == target &&
    (rhs.id() == ID_plus || rhs.id() == ID_minus || rhs.id() == ID_mult ||
     rhs.id() == ID_div || rhs.id() == ID_mod))
  {
    const auto *binary = source.as_if<BinaryExpression>();
    const auto is_widened = [&](const Expression &operand)
    {
      const auto *cast = operand.as_if<ConversionExpression>();
      return cast && cast->conversionKind != ConversionKind::Explicit &&
             cast->operand().type->getBitWidth() < source.type->getBitWidth();
    };
    if(binary && is_widened(binary->left()) && is_widened(binary->right()))
    {
      rhs.type() = target;
      for(auto &operand : rhs.operands())
        if(operand.id() == ID_typecast)
          operand.type() = target;
    }
  }
  if(
    rhs.id() == ID_typecast && rhs.type() == target &&
    !aggregate(to_typecast_expr(rhs).op().type()))
    rhs.type() = target;
  return typecast_exprt::conditional_cast(rhs, target);
}
} // namespace slang_to_ebmc
