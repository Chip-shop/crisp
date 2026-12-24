#ifndef EBMC_SLANG_EXPR_H
#define EBMC_SLANG_EXPR_H

#include "slang_context.h"

namespace slang_to_ebmc
{
struct type_lowerert
{
  const lowering_contextt &ctx;
  const module_scopet &current;

  static size_t tag_bits(const Type &);
  const DeclaredType &alias_target(const TypeAliasType &) const;
  typet type(
    const Type &t,
    SourceLocation at,
    const ValueSymbol *decl = nullptr,
    bool storage = true,
    const syntax::DataTypeSyntax *target = nullptr) const;
  exprt literal(const SVInt &n, const typet &t, SourceLocation at) const;
  static exprt written_literal(const syntax::ExpressionSyntax &);
  std::optional<exprt> written_identifier(
    const syntax::ExpressionSyntax &,
    bool function,
    bool assertion = false) const;
  std::optional<exprt>
  written_constant(const syntax::ExpressionSyntax &expr) const;
  std::optional<typet> declaration_type(
    const syntax::DataTypeSyntax *written,
    bool wire_port = false) const;

private:
  std::optional<typet>
  evaluated_enum_base(const syntax::EnumTypeSyntax &spec) const;
};

// Read-only system functions known to the bridge. Classification alone
// does not imply support for lowering a particular call.
enum class system_functiont
{
  signedness_cast,
  sampled,
  bit_vector,
  enum_method,
  countbits,
  unknown
};

bool array_query(std::string_view name);
system_functiont system_function(std::string_view name);

struct expr_lowerert
{
  const lowering_contextt &ctx;
  const module_contextt &current;
  const procedure_statet &procedure;
  const sampling_statet &samples;
  const type_lowerert &types;
  mutable std::size_t next_cold = 0;

  mutable std::vector<std::pair<const Symbol *, exprt>> bindings{};
  exprt match(const Pattern &, const exprt &) const;
  template <typename Conditions>
  exprt matches(const Conditions &conditions) const
  {
    exprt::operandst tests;
    for(const auto &condition : conditions)
    {
      const auto &e = *condition.expr;
      if(has_effect(e, false))
        ctx.gap(e.sourceRange.start(), "effectful pattern condition");
      auto value = expression(e);
      tests.push_back(
        condition.pattern ? match(*condition.pattern, value) : boolean(value));
    }
    return conjunction(tests);
  }

  static irep_idt unary_id(UnaryOperator);
  static irep_idt binary_id(BinaryOperator);
  std::optional<int64_t>
  integer_constant(const Expression &e, bool conditional = false) const;
  std::string spelling(const Expression &expr) const;
  static bool same_layout(const typet &, const typet &);
  std::optional<irep_idt>
  aggregate_kind(const Expression &, const exprt &) const;
  exprt sampling_edge(const TimingControl &) const;
  exprt expression(const Expression &e, bool as_lvalue = false) const;
  exprt assignment_rhs(const AssignmentExpression &, const typet &target) const;
  exprt assignment_value(const Expression &source, const typet &target) const;
  verilog_function_callt
  call(const CallExpression &expr, bool as_statement) const;
  exprt constant(
    const ConstantValue &,
    const typet &,
    SourceLocation,
    const Expression *init = nullptr) const;
  void constant_call_spelling(const CallExpression &call, exprt &value) const;
  bool x_parameter(const Symbol &) const;
  exprt element_of(const symbolt &, int64_t index, const typet &) const;
  exprt x_constant(const SVInt &, const typet &, SourceLocation) const;

  exprt membership(
    const Expression &left,
    std::span<const Expression *const> items,
    CaseStatementCondition condition = CaseStatementCondition::Inside,
    const exprt *captured = nullptr) const;

private:
  ConstantValue folded_value(const Expression &) const;
  void widen(SourceLocation at, std::string what) const;

  // Calls
  exprt call_expression(const CallExpression &) const;
  exprt signedness_cast(const CallExpression &) const;
  exprt enum_method(const CallExpression &) const;
  exprt bit_vector_call(const CallExpression &) const;

  // Sampled-value calls
  struct sampled_callt;
  exprt sampled_call(const CallExpression &) const;
  exprt current_sample(const CallExpression &) const;
  sampled_callt sampled_arguments(const CallExpression &) const;
  std::optional<exprt> cold_signal(const sampled_callt &) const;
  bool reads_cold_frame(const sampled_callt &) const;
  SVInt default_sample(const sampled_callt &) const;
  std::optional<exprt> cold_default(
    const sampled_callt &,
    const exprt &value,
    const SVInt &initial) const;
  exprt sample_history(
    const sampled_callt &,
    const exprt &value,
    const SVInt &initial,
    const std::optional<exprt> &cold) const;
  exprt native_history(
    const sampled_callt &,
    exprt value,
    const std::optional<exprt> &cold) const;

  // Names, members and streams
  std::optional<exprt>
  bound_value(const ValueExpressionBase &, bool as_lvalue) const;
  void check_unwritten(const ValueExpressionBase &) const;
  std::optional<exprt> reset_register(const ValueExpressionBase &) const;
  exprt named_value(const ValueExpressionBase &, bool as_lvalue) const;
  exprt member_access(const MemberAccessExpression &, bool as_lvalue) const;
  exprt
  streaming(const StreamingConcatenationExpression &, bool as_lvalue) const;

  // Literals, patterns and conversions
  std::optional<exprt> folded_vector(const Expression &, const typet &) const;
  exprt tagged_union(const TaggedUnionExpression &, const typet &) const;
  exprt assignment_pattern(
    const AssignmentPatternExpressionBase &,
    const typet &,
    bool as_lvalue) const;
  exprt rebound_element(const Expression &, const typet &) const;
  exprt integer_literal(const Expression &, const SVInt &, const typet &) const;
  exprt conversion(const ConversionExpression &, typet, bool as_lvalue) const;
  exprt bitstream_cast(exprt, const typet &, SourceLocation) const;
  exprt aggregate_conversion(
    exprt value,
    const typet &target,
    SourceLocation at) const;

  // Operators
  exprt unary(const UnaryExpression &, typet) const;
  exprt inside(const InsideExpression &, const typet &) const;
  exprt
  folded_string_test(const Expression &, const typet &, const char *what) const;
  exprt binary(const BinaryExpression &, const typet &) const;
  exprt four_valued_binary(
    const BinaryExpression &,
    irep_idt id,
    const typet &,
    exprt lhs,
    exprt rhs) const;
  exprt two_valued_binary(
    const BinaryExpression &,
    irep_idt id,
    typet,
    exprt lhs,
    exprt rhs) const;
  void match_equality_operands(const BinaryExpression &, exprt &lhs, exprt &rhs)
    const;
  exprt power(const BinaryExpression &, const typet &) const;
  exprt conditional(const ConditionalExpression &, typet) const;
  exprt pattern_conditional(const ConditionalExpression &, const typet &) const;
  exprt
  unpacked_conditional(const ConditionalExpression &, const typet &) const;
  exprt concatenation(const ConcatenationExpression &, bool as_lvalue) const;
  exprt concatenation_operand(
    const Expression &,
    SourceLocation at,
    bool as_lvalue) const;
  exprt replication(const ReplicationExpression &, bool as_lvalue) const;

  // Selects
  struct part_boundst
  {
    irep_idt id;
    exprt left;
    int64_t right;
  };
  exprt select_source(
    const Expression &,
    bool as_lvalue,
    const std::string &select,
    SourceLocation at) const;
  void mark_dynamic_read(exprt &, const Expression &, bool as_lvalue) const;
  std::optional<exprt> reset_lane(const ElementSelectExpression &) const;
  exprt element_select(
    const ElementSelectExpression &,
    const typet &,
    bool as_lvalue) const;
  exprt flat_element(
    const ElementSelectExpression &,
    const typet &,
    exprt src,
    std::optional<int64_t> index,
    const exprt &selector) const;
  exprt array_element(
    const ElementSelectExpression &,
    exprt src,
    std::optional<int64_t> index,
    exprt selector,
    bool as_lvalue) const;
  exprt range_select(
    const RangeSelectExpression &,
    const typet &,
    bool as_lvalue) const;
  exprt dynamic_slice(
    const RangeSelectExpression &,
    const typet &,
    const exprt &src,
    int64_t width) const;
  exprt array_slice(
    const RangeSelectExpression &,
    const irep_idt &id,
    const typet &,
    exprt src,
    int64_t right,
    bool as_lvalue) const;
  part_boundst part_bounds(
    const RangeSelectExpression &,
    irep_idt id,
    const typet &source,
    int64_t right) const;
  part_boundst
  flat_bounds(const RangeSelectExpression &, const part_boundst &) const;
  int64_t part_select_bound(const Expression &e) const;
  void check_index(const Expression &selected, int64_t index, SourceLocation at)
    const;
};
} // namespace slang_to_ebmc

#endif
