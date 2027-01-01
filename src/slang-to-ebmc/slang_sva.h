#ifndef EBMC_SLANG_SVA_H
#define EBMC_SLANG_SVA_H

#include "slang_expr.h"

namespace slang_to_ebmc
{
struct assertion_statet
{
  std::map<const Expression *, lowering_gapt> invalid_defaults;
  // Only slices reached from unsampled disable conditions in this module.
  using slicet = std::pair<uint64_t, uint64_t>;
  std::map<const ValueSymbol *, std::map<slicet, bool>> disable_drivers;
  const Scope *declaration = nullptr;
  std::string scope;
  std::map<irep_idt, symbolt> pending_locals;
  std::size_t instance = 0;
  std::size_t counter = 0;
  sampling_statet samples;
};

struct sva_lowerert
{
  lowering_contextt &ctx;
  module_contextt &current;
  assertion_statet &assertions;
  const type_lowerert &types;
  const expr_lowerert &exprs;
  const Scope *flat_scope = nullptr;
  const analysis::AnalysisManager *history_drivers = nullptr;

  bool reporting_action(const Statement *, bool fatal = false) const;
  bool shared_clock(const Symbol *) const;
  void guard_history(const Statement &);
  verilog_statementt
  diagnostic_assertion(SourceLocation, std::string name, exprt condition);
  void index_assertion_locals(const InstanceSymbol &, indexed_designt &);
  void named_declaration(const Symbol &symbol);
  verilog_statementt
  assertion(const Statement &, const std::string &label, assertion_sitet site);
  verilog_statementt procedural_checker(const Symbol &);
  void assertion_item(const Statement &body, SourceLocation at);
  void clocking_item(const ClockingBlockSymbol &);
  std::optional<exprt> default_disable(const Expression &);

private:
  const Symbol *clocking_block(const ClockingBlockSymbol &);
  exprt disable_condition(
    const Expression &,
    bool bound_input = false,
    bool settle = false) const;
  void assertion_declarations(
    const Symbol &,
    const syntax::SyntaxList<syntax::LocalVariableDeclarationSyntax> &,
    verilog_sequence_property_declaration_baset &);
  exprt match_items(exprt, std::span<const Expression *const>, SourceLocation)
    const;
  static irep_idt unary_property_id(
    UnaryAssertionOperator,
    const syntax::SelectorSyntax * = nullptr);
  static irep_idt binary_property_id(BinaryAssertionOperator);
  exprt declaration_body(const syntax::SyntaxNode &node) const;
  exprt
  written_node(const syntax::SyntaxNode &, irep_idt, exprt::operandst) const;
  exprt written_repetition(
    const syntax::SyntaxNode &,
    exprt body,
    const syntax::SequenceRepetitionSyntax *) const;
  exprt written_name(const syntax::SyntaxNode &) const;
  std::optional<exprt> sva_operator(const syntax::SyntaxNode &) const;
  exprt written_call(const syntax::InvocationExpressionSyntax &) const;
  exprt named_call(
    const AssertionInstanceExpression &call,
    AssertionKind kind,
    bool sequence) const;
  exprt assertion_value(const Expression &source, const typet &target) const;
  symbolt
  new_property(AssertionKind kind, std::string label, SourceLocation at);
  verilog_statementt property_statement(
    symbolt,
    irep_idt id,
    const std::string &label,
    exprt condition,
    std::optional<deferred_reportt> report = {});
  constant_exprt delay_bound(const syntax::ExpressionSyntax &, uint32_t) const;
  exprt repeat_sequence(
    const SequenceRepetition &,
    const syntax::SyntaxNode *,
    exprt,
    SourceLocation) const;
  std::size_t
  check_sequence(const exprt &, SourceLocation, bool trigger = false) const;
  std::size_t
  expand_sequence(exprt &, SourceLocation, bool locals = false) const;
  exprt disabled_property(exprt reset, exprt body, SourceLocation) const;
  exprt triggered(const CallExpression &, AssertionKind) const;
  exprt
  assertion_expr(const AssertionExpr &, AssertionKind, bool sequence) const;
  static irep_idt abort_id(const AbortAssertionExpr &);
  exprt sequence_concatenation(
    const SequenceConcatExpr &,
    AssertionKind,
    SourceLocation) const;
  std::optional<exprt> sequence_composition(
    const BinaryAssertionExpr &,
    AssertionKind,
    SourceLocation) const;

  // Event slots
  struct clocked_propertyt;
  exprt
  clocked_predicate(const ConcurrentAssertionStatement &, bool module_level);

  // The cycle model
  struct propertyt;
  exprt property_condition(
    const ConcurrentAssertionStatement &,
    bool module_level,
    bool unlabeled,
    bool guarded);
  exprt gated_property(
    exprt body,
    const exprt &enable,
    const exprt &reset,
    bool cover,
    SourceLocation) const;
  void reject_invalid_default(const Expression *fallback) const;
  const Symbol *property_clock(propertyt &);
  void check_property_scope(propertyt &) const;
  bool two_state_monitor(const propertyt &) const;
  void check_property_form(propertyt &) const;
  void check_named_use(
    propertyt &,
    const AssertionInstanceExpression &,
    bool in_trigger);
  void check_property_calls(propertyt &);
  void check_process_clock(const propertyt &) const;
  exprt lowered_property(const propertyt &) const;

  const Symbol *assertion_clock(const TimingControl &timing);
  bool excludes_first_frame(const Expression &) const;
  std::set<irep_idt> reset_disables(const Expression &condition) const;
  std::vector<CaseAssertionExpr::ItemGroup>
  ordered_case(const CaseAssertionExpr &, SourceLocation) const;
  std::optional<exprt>
  temporal_property(const AssertionExpr &, AssertionKind, SourceLocation) const;
  bool same_tick(
    const AssertionExpr &,
    const Symbol *clock,
    std::vector<const Expression *> &disables) const;
};
} // namespace slang_to_ebmc

#endif
