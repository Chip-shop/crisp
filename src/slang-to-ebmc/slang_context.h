#ifndef EBMC_SLANG_CONTEXT_H
#define EBMC_SLANG_CONTEXT_H

#include <util/cmdline.h>
#include <util/message.h>
#include <util/symbol_table.h>

#include <slang/ast/ASTVisitor.h>
#include <slang/driver/Driver.h>
#include <slang/syntax/SyntaxFwd.h>
#include <slang/syntax/SyntaxNode.h>
#include <slang/util/ScopeGuard.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_frontend_attrs.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>

#include "slang_frontend.h"
#include "slang_index.h"

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace slang_to_ebmc
{
using namespace slang;
using namespace slang::ast;

// --------------------------------------------------------------------------
// Gaps: constructs without a lowering
// --------------------------------------------------------------------------

// Native EBMC can check a design with unsupported syntax. It drops the edge
// of every process, so it must never retry a clock, reset or sampling gap.
enum class gap_kindt
{
  syntax,
  timing
};

struct lowering_gapt
{
  source_locationt location;
  std::string construct;
  gap_kindt kind = gap_kindt::syntax;
};

source_locationt location(const SourceManager &sources, SourceLocation loc);

// --------------------------------------------------------------------------
// Checks before the lowering
// --------------------------------------------------------------------------

// What the binding checks may assume: an elaborated design, one whose
// elaboration is incomplete, or one that native EBMC will elaborate again.
enum class assertion_checkt
{
  elaborated,
  incomplete,
  retry
};
const ConcurrentAssertionStatement *
module_assertion(const ProceduralBlockSymbol &);
// A Boolean over the current state, without calls. A caller with a complete
// function index may also allow proven pure calls.
const SimpleAssertionExpr *
state_predicate(const AssertionExpr &, const declaration_scratcht *design = nullptr);
bool declared_disable(const AssertionExpr &);
bool parameterized_assertion(const syntax::SyntaxNode &);
// Dominance order: none < cost < unsafe. Any unsafe hazard overrides a
// cost hazard during whole-design retry; do not reorder these enumerators.
enum class temporal_hazard_kindt
{
  none,
  cost,
  unsafe
};
static_assert(
  temporal_hazard_kindt::none < temporal_hazard_kindt::cost &&
  temporal_hazard_kindt::cost < temporal_hazard_kindt::unsafe);

struct temporal_hazardt
{
  temporal_hazard_kindt kind = temporal_hazard_kindt::none;
  const char *reason = nullptr;
  explicit operator bool() const
  {
    return kind != temporal_hazard_kindt::none;
  }
};

// --------------------------------------------------------------------------
// Clocks and resets
// --------------------------------------------------------------------------

// An always process with asynchronous resets
struct async_resett
{
  const Symbol *clock;
  const SignalEventControl *edge;
  std::vector<const Symbol *> resets;
  std::vector<const ConditionalStatement *> tests;
  bool canonical = true;
  // The reset test covers the whole body, and repeating a reset arm at the
  // next clock edge stores the same constants again.
  bool governed = true;
};

// The clock domains of an elaborated design. The cycle model is sound only
// for `single`: there, every edge is proven to be the same edge of one input.
struct clock_auditt
{
  enum class domaint
  {
    single,
    multiple,
    unresolved
  };
  struct clockt
  {
    EdgeKind edge = EdgeKind::PosEdge;
    const Symbol *symbol = nullptr;
    std::string label;
    SourceLocation location;
  };
  std::vector<clockt> clocks;
  // An event without a proven top-level input edge, and why.
  std::optional<std::pair<SourceLocation, std::string>> unresolved;
  bool unrecognized = false;
  SourceLocation unrecognized_at;
  // Asynchronous resets that logic derives from top-level inputs and at most
  // one register bit
  std::set<const Symbol *> resets;
  // Clocks that are only another name of a top-level input, or a gated one
  std::map<const Symbol *, const Symbol *> aliases;
  clock_gatest gates;
  domaint domain() const
  {
    return unresolved           ? domaint::unresolved
           : clocks.size() <= 1 ? domaint::single
                                : domaint::multiple;
  }
  // Reject a design that the cycle model or native EBMC cannot represent.
  void require_single(const SourceManager &) const;
  bool single_clock() const
  {
    return !unrecognized && clocks.size() <= 1;
  }
};

inline bool interface_member(const Symbol &s)
{
  const auto *body = s.getParentScope()->getContainingInstance();
  return body &&
         body->getDefinition().definitionKind == DefinitionKind::Interface;
}

bool direct_input(const Symbol &signal);
const ClockingBlockSymbol *clocking_reference(const TimingControl &);
const Symbol *process_edge(const TimingControl &timing);
// The signal that a one-bit test compares with the given level
const Symbol *reset_test(const Expression &, bool active_high);
std::optional<async_resett>
async_reset(const TimedStatement &, bool allow_negedge = false);
// The variable of a loop with a single initializer, and its first value.
std::pair<const ValueSymbol *, const Expression *>
loop_initializer(const ForLoopStatement &);
clock_auditt audit_clock_domains(Compilation &compilation);
// A process that only displays messages. It has no effect in any cycle, so
// its event, such as the other clock edge, constrains nothing.
bool display_process(const ProceduralBlockSymbol &);

// --------------------------------------------------------------------------
// Temporal hazards and assertion bindings
// --------------------------------------------------------------------------

// On a retry, native decides abort exactness; the other hazards stay.
temporal_hazardt temporal_hazard(
  const AssertionExpr &,
  bool disabled,
  bool cover,
  bool retry = false);
std::map<const Expression *, uint32_t> history_frames(const AssertionExpr &);
struct temporal_retryt
{
  std::set<const syntax::SyntaxNode *> checked;
  std::optional<std::pair<SourceLocation, const char *>> cost_warning;
  void bind(Compilation &, const SourceManager &, bool single_clock);
  // The reason a statement or node cannot be handed to native, or nullptr.
  const char *
  unsafe(const syntax::SyntaxNode &, const std::set<std::string_view> &) const;
};

// Reject named assertions that native EBMC or the lowering would misread.
void check_assertion_bindings(
  Compilation &compilation,
  const SourceManager &sources,
  assertion_checkt mode,
  messaget &message);

// --------------------------------------------------------------------------
// Expression helpers
// --------------------------------------------------------------------------

exprt node(irep_idt id, typet type, exprt::operandst operands);
exprt boolean(exprt value, bool four_state = false);

inline bool aggregate(const typet &type)
{
  return type.id() == ID_array || type.id() == ID_struct ||
         type.id() == ID_union;
}

// Whether an expression has an executable effect (a call or an update);
// with match, the expression itself may be an assignment or increment.
// A caller with a complete function index may also allow proven pure calls.
bool has_effect(
  const Expression &,
  bool match,
  const declaration_scratcht *design = nullptr,
  bool allow_samples = false);

// --------------------------------------------------------------------------
// State of the lowering, from the whole design to one property
// --------------------------------------------------------------------------

// Recovery spans the whole design, including module changes.
struct recovery_statet
{
  const bool strict;
  bool four_state = false;
  bool inject = false; // The run with an injected default clock.
  std::vector<lowering_gapt> property_gaps{};
  // What the run checks: every assumption, and the assertions with these
  // names or, without names, all of them. A listing checks nothing.
  std::optional<std::set<std::string>> checked{};
  bool listing = false;
  std::vector<lowering_gapt> checked_gaps{}; // The property gaps among them.
  // Report each construct once per source site, even across instances.
  // Retry still depends on the first widening in traversal order.
  using noticet = std::pair<SourceLocation, std::string>;
  mutable std::optional<noticet> first_widening{};
  mutable std::set<noticet> widenings{};
  mutable std::set<noticet> omissions{};
  // Inside property-local recovery (a named assertion declaration, an
  // assertion, a default disable): its gaps never send the design to native,
  // so nothing lowered there widens the design.
  std::size_t property_depth = 0;
  std::map<const Symbol *, lowering_gapt> invalid_declarations{};

  [[nodiscard]] auto property_scope()
  {
    ++property_depth;
    return ScopeGuard([this] { --property_depth; });
  }

  void widen(SourceLocation at, std::string what) const;
  void
  unsupported_property(symbolt &symbol, AssertionKind kind, lowering_gapt gap);
};

// The design, its options and the symbol table under construction
struct lowering_contextt
{
  const SourceManager &sources;
  const Compilation &compilation;
  const declaration_scratcht &scratch;
  recovery_statet recovery;
  const indexed_designt &design = scratch.design;
  verilog_semanticst semantics{};
  const irep_idt root = verilog_module_symbol(verilog_root_module_name());
  std::map<const Symbol *, irep_idt> identifiers{};
  symbol_tablet symbols{};
  std::map<irep_idt, symbol_exprt> udp_ones{};
  // The register behind a variable with an asynchronous reset, or behind the
  // part of it that a static select names
  struct reset_targett
  {
    const ProceduralBlockSymbol *owner;
    const Expression *select = nullptr;
    std::vector<std::pair<const Expression *, const Expression *>> branches;
    std::optional<exprt> packed_reset;
    irep_idt backing;
  };
  // The first and last bit of the part; null denotes one owner for the entire
  // variable.
  using bit_boundst = std::optional<std::pair<uint64_t, uint64_t>>;
  using reset_elementst = std::map<bit_boundst, reset_targett>;
  std::map<const Symbol *, reset_elementst> reset_targets{};

  [[noreturn]] void gap(
    SourceLocation at,
    std::string what,
    gap_kindt kind = gap_kindt::syntax) const;
  [[noreturn]] void timing_gap(SourceLocation at, std::string what) const
  {
    gap(at, std::move(what), gap_kindt::timing);
  }
  void add(symbolt symbol);
  void check_attributes(const Symbol &s) const;
};

// The scope that names are declared and looked up in
struct module_scopet
{
  std::string prefix;
  size_t instance_prefix_length = 0;
  irep_idt module;
  const Scope *scope = nullptr;
  std::string lexical_prefix;
  const syntax::ModuleDeclarationSyntax *module_source = nullptr;
  bool top = false;
  bool generate_region = false;
  bool in_checker() const
  {
    const auto *owner = scope->getContainingInstanceOrChecker();
    return owner && owner->kind == SymbolKind::CheckerInstanceBody;
  }
};

// Names, output and clock constraints shared by RTL and assertions.
struct module_contextt
{
  module_scopet names;
  const syntax::SyntaxNode *last_declaration = nullptr;
  verilog_module_exprt items;
  const Symbol *clock = nullptr;
  const Symbol *process_clock = nullptr;
  const exprt *process_event = nullptr;
  const Expression *compound_lhs = nullptr;

  symbolt named_symbol(
    const lowering_contextt &ctx,
    irep_idt base,
    const typet &t,
    SourceLocation at) const;
  const SignalEventControl &
  posedge(const lowering_contextt &ctx, const TimingControl &timing) const;
  bool reset_domain(const indexed_designt &design, const Symbol *clock) const;
};

// Where an assertion statement occurs
enum class assertion_sitet
{
  module,
  procedural_checker,
  procedural,
  unguarded,
  loop,
  restricted
};

// The process or subroutine being lowered
struct procedure_statet
{
  const ProceduralBlockSymbol *process = nullptr;
  const SubroutineSymbol *subroutine = nullptr;
  // Definite assignment tracks subroutine locals or, in a legacy always,
  // signals absent from the event list that could still read their entry value.
  std::set<const Symbol *> unwritten_locals;
  // A listed slice can cover one read of a pending symbol but not another.
  std::set<const Expression *> covered_reads;
  std::map<const Symbol *, exprt> iterators;
  struct named_blockt
  {
    irep_idt name;
    bool disabled = false;
    std::set<const Symbol *> unwritten;
  };
  std::map<const Symbol *, named_blockt> named_blocks;
  unsigned loop_depth = 0;
  struct gated_writest *gated_writes = nullptr;
  bool unevaluated_branch = false;
  // The checks of an initial block after a time delay hold in every state.
  bool delayed_checks = false;

  assertion_sitet assertion_site(bool unguarded = false) const
  {
    return subroutine   ? assertion_sitet::restricted
           : loop_depth ? assertion_sitet::loop
           : unguarded  ? assertion_sitet::unguarded
                        : assertion_sitet::procedural;
  }
};

// Expression lowering only needs the current sampling and local bindings.
struct sampling_statet
{
  const Symbol *active = nullptr;
  const exprt *edge = nullptr;
  const exprt *gate = nullptr; // Enable of the assertion's cycle clock
  bool control = false; // Abort or disable condition.
  bool unsampled = false; // EBMC reads registers after the clock edge.
  bool shared = false;
  bool monitor = false;
  bool child = false; // As monitor, in an instance below the top.
  // The reset disables every attempt that starts in the first frame.
  std::set<irep_idt> reset_mask;
  mutable std::set<irep_idt> used_reset_ports;
  // Earliest frame after an attempt's start for each sampled call.
  std::map<const Expression *, uint32_t> frames;
  std::map<const Symbol *, exprt> locals;
  std::map<const CallExpression *, exprt> triggered;
};
} // namespace slang_to_ebmc

#endif
