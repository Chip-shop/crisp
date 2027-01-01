#ifndef EBMC_SLANG_INDEX_H
#define EBMC_SLANG_INDEX_H

#include <util/irep.h>

#include <slang/ast/ASTVisitor.h>
#include <slang/syntax/SyntaxFwd.h>
#include <slang/syntax/SyntaxNode.h>

#include <filesystem>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>

class cmdlinet;

namespace slang_to_ebmc
{
using namespace slang;
using namespace slang::ast;

class clock_passt;
struct lowering_contextt;

// Clocks that latch-based gates such as `clk_o = en_latch & clk` derive from
// the one clock of the design. Each frame is just before an edge of that
// clock: the enable latch is transparent, and the gated clock rises in this
// frame if the latch is high. A gated clock therefore has the value of its
// enable in the model.
struct clock_gatest
{
  // Every signal that carries a gated clock
  std::set<const Symbol *> clocks;
  // The ungated clock operand of each gate: high at the edge
  std::set<const Expression *> operands;
  // The enable latches, with the assignment that is open before each edge
  std::map<const ProceduralBlockSymbol *, const AssignmentExpression *> latches;
};
bool level_sensitive(const TimingControl &);

struct diagnostic_taskst
{
  static diagnostic_taskst parse(const cmdlinet &);
  bool enabled = false, warning = false, error = false;
};

// Facts from the initial scans. A resident design publishes this index only
// after indexing every port and process. Cone queries borrow it read-only.
struct indexed_designt
{
  const clock_passt *clocks = nullptr;
  // Alias proof only. Explicit events need no common clock domain.
  const clock_passt *event_clocks = nullptr;
  clock_gatest gates;
  // Whether the event is the edge of a gated clock
  bool gated(const TimingControl &) const;
  // The clock that an event samples, or null for a gated clock, which only
  // some callers can represent
  const Symbol *canonical(const Symbol *) const;
  bool same_clock(const Symbol *, const Symbol *) const;
  struct clock_domaint
  {
    const Symbol *signal = nullptr;
    bool mixed = false;
    // Recognized async-reset processes: their clock, the clock of the plain
    // posedge processes, and whether every edge-triggered process is one of
    // the two. Legacy always retains both edges.
    const Symbol *reset_clock = nullptr, *plain = nullptr;
    bool reset_only = true;
  };
  std::map<irep_idt, clock_domaint> process_clocks;
  std::map<const Symbol *, const Symbol *> input_origins;
  // Resets that logic derives, from the clock audit
  std::set<const Symbol *> derived_resets;
  std::set<const Symbol *> top_inputs;
  // First-frame values and the full set of port bindings each relies on.
  std::unordered_map<const Symbol *, bool> reset_levels;
  std::unordered_map<const Symbol *, std::set<irep_idt>> reset_ports;
  std::optional<bool>
  reset_value(const Expression &, const Scope &, std::set<irep_idt> &) const;
  // Signals that something inside the design writes.
  std::set<const Symbol *> driven;
  // Inputs that no clock tick changes: undriven top-level inputs, and ports
  // connected to an expression of only constants and other steady inputs.
  std::set<const Symbol *> steady_inputs;
  std::set<const Symbol *> unavailable_defaults;
  std::set<const Symbol *> assertion_clocks;
  std::map<const ProceduralBlockSymbol *, const TimingControl *> timed_initials;
  std::map<SourceLocation, const syntax::DelayedSequenceElementSyntax *> delays;
  std::map<const syntax::SyntaxNode *, irep_idt> block_ids;
  std::set<const syntax::SyntaxNode *> redeclarations;
  void index_live_calls(const InstanceSymbol &, const lowering_contextt &);
  std::map<const CallExpression *, ConstantValue> folded_calls;
  // A non-null guard is false at every runtime call of this function.
  std::map<const SubroutineSymbol *, const ConditionalStatement *> live_calls;
  std::map<const Symbol *, const AssertionInstanceExpression *> local_examples;
  // `#0 x = v;` statements of initial blocks that lower as the assignment.
  std::set<const Statement *> zero_delay;

  void index_zero_delay(const InstanceSymbol &, const Compilation &);
  void index_top_inputs(const InstanceSymbol &);
  void index_reset(const InstanceSymbol &, std::string expression);
  void index_port(const InstanceSymbol &, const PortSymbol &, irep_idt);
  void index_process(const irep_idt &module, const ProceduralBlockSymbol &);
};

// A full lowering or injection builds its own index. A cone uses the resident
// index and leaves local empty, including for CLI cuts that disable the
// first-frame reset contract for this request alone.
struct declaration_scratcht
{
  explicit declaration_scratcht(
    const indexed_designt *shared = nullptr,
    bool cuts = false)
    : design(shared ? *shared : local), resets(cuts ? local : design)
  {
  }
  declaration_scratcht(const declaration_scratcht &) = delete;

  indexed_designt local;
  const indexed_designt &design, &resets;
  diagnostic_taskst diagnostics;
  bool proxy = false;
  bool check_qualifiers = false;
  // Report a reachable $warning, $error or $fatal as an omitted check.
  bool omit_reports = false;
  std::map<std::filesystem::path, std::string> input_paths;
  std::map<irep_idt, irept> declaration_attributes;
  std::map<const SubroutineSymbol *, bool> reaches_recursion;
  std::set<const SubroutineSymbol *> pure_functions;
  bool pure_call(const CallExpression &) const;
  std::set<const SubroutineSymbol *> value_returns;
  // Slang's synthetic alias links to the parameter but has no type syntax.
  std::map<const Type *, const DeclaredType *> type_parameters;
  // Expanded labels share one declarator. Keep them in declaration order
  // by scope prefix and declarator, so a written initializer
  // takes slang's evaluated value for this elaboration: one declaration is
  // shared by every parameterization and generate iteration.
  std::map<
    std::pair<std::string, const syntax::SyntaxNode *>,
    std::vector<const EnumValueSymbol *>>
    enumerators;
  // Elaborated enum types by scope prefix and syntax, so a 1-D packed base
  // range whose written bounds cannot be expressed takes slang's evaluated
  // range for this elaboration.
  std::map<
    std::pair<std::string, const syntax::EnumTypeSyntax *>,
    const EnumType *>
    enum_bases;
  bool index_calls(const SubroutineSymbol &);
};
} // namespace slang_to_ebmc

#endif
