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

  exprt membership(
    const Expression &left,
    std::span<const Expression *const> items,
    CaseStatementCondition condition = CaseStatementCondition::Inside,
    const exprt *captured = nullptr) const;

private:
  exprt power(const BinaryExpression &, const typet &) const;
  exprt enum_method(const CallExpression &) const;
  exprt bit_vector_call(const CallExpression &) const;
  int64_t part_select_bound(const Expression &e) const;
  void check_index(const Expression &selected, int64_t index, SourceLocation at)
    const;
  exprt aggregate_conversion(
    exprt value,
    const typet &target,
    SourceLocation at) const;
  exprt sampled_call(const CallExpression &) const;
};
} // namespace slang_to_ebmc

#endif
