#ifndef EBMC_SLANG_CLOCK_H
#define EBMC_SLANG_CLOCK_H

#include <slang/analysis/AnalysisManager.h>
#include <slang/analysis/ValueDriver.h>

#include "slang_context.h"

namespace slang_to_ebmc
{
const Scope *driver_scope(const Scope &, const analysis::AnalysisManager &);
bool static_part(const ValuePath &, const declaration_scratcht &);
const Expression *port_expression(const PortConnection &);
const ValueSymbol *scalar_clock_signal(const Expression *);
struct statement_lowerert;
struct sva_lowerert;

// Keep the typed lvalue for EBMC. Slang's physical bit bounds are used
// only to prove ownership and match normal writes with reset assignments.
struct gated_writest
{
  using targett = std::tuple<irep_idt, uint64_t, uint64_t>;
  std::map<exprt, targett> targets;
  void record(
    const statement_lowerert &,
    const AssignmentExpression &,
    const exprt &,
    exprt &);
};

struct gate_resett
{
  const ValueSymbol *signal;
  const ConditionalStatement *body;
  bool active_low;
};

// The ordinary edge check and the optional single-clock proof both follow
// elaborated scalar port and continuous-assignment connections.
class clock_linkst
{
protected:
  analysis::AnalysisManager &am;
  std::map<const Expression *, const ValueSymbol *> connections;
  struct clock_linkt
  {
    const ValueSymbol *source;
    const Symbol *driver;
  };
  std::map<const ValueSymbol *, clock_linkt> clock_links{};
  std::set<const ValueSymbol *> clock_inputs{};
  const ValueSymbol *analyzed_value(const ValueSymbol &) const;

public:
  clock_linkst(analysis::AnalysisManager &, const InstanceSymbol &);
};

// Optional single-clock proof. Only verified scalar pass-throughs can
// replace a sampling edge. An ordinary data reference keeps its own net.
class clock_passt : private clock_linkst
{
  lowering_contextt &ctx;
  const ValueSymbol *master = nullptr;
  std::string name(const Symbol &s) const
  {
    return id2string(ctx.root) + "." + s.getHierarchicalPath();
  }
  bool owns_reset_target(
    const ValueSymbol &,
    const ProceduralBlockSymbol &,
    uint64_t,
    uint64_t) const;
  const ValueSymbol *
  clock_source(const ValueSymbol &, SourceLocation diagnose = {}) const;
  static const SignalEventControl *first_event(const TimedStatement &);
  static std::optional<gate_resett> match_async_reset(const TimedStatement &);
  struct clock_gate_brancht
  {
    const InstanceSymbol *instance;
    std::string input, enable;
  };
  struct clock_gatet
  {
    const InstanceSymbol *sync = nullptr;
    std::map<std::string, std::string> ports;
    std::map<std::string, const ValueSymbol *> signals;
    std::string clock, reset_n, test, output, reset;
    std::string enable;
    std::map<std::string, clock_gate_brancht> branches;
    std::map<std::string, const Expression *> input_values;
    std::map<std::string, const ValueSymbol *> output_sources;
  };
  std::optional<clock_gatet> clock_gate{};
  std::map<std::string, std::string> gate_connections{};
  std::string connected_signal(std::string) const;
  std::string clock_gate_enable(const std::string &) const;

  const Expression *clock_gate_value_source(const ValueSymbol &) const;
  const ProceduralBlockSymbol *
  clock_gate_register_driver(const ValueSymbol &) const;
  enum class clock_gate_resett
  {
    External,
    Synchronized,
    Independent
  };
  std::optional<clock_gate_resett>
  clock_gate_reset_source(const gate_resett &, bool allow_independent) const;
  bool certifies_clock_gate_reset(const ValueSymbol &) const;
  void verify_clock_gate_enable(const Expression &) const;
  void emit_clock_gate_branch(const clock_gate_brancht &, exprt &) const;
  void load_clock_gate(const std::string &, const InstanceSymbol &);
  void emit_clock_gate(exprt &) const;
  void emit_clock_environment(exprt &) const;

public:
  clock_passt(
    lowering_contextt &,
    analysis::AnalysisManager &,
    const InstanceSymbol &,
    const cmdlinet &,
    verilog_elaborationt &);
  const ValueSymbol *event_source(const Expression &) const;
  const Symbol *canonical(const Symbol *) const;
  const Symbol *process_clock(const TimedStatement &) const;
  void check_domains() const;
  bool has_contract() const
  {
    return clock_gate.has_value();
  }
  bool replaces(const InstanceSymbol &) const;
  void emit(const InstanceSymbol &, exprt &) const;
  static const Expression *
  wire_initializer(const ValueSymbol &, const analysis::AnalysisManager &);
  const Expression *wire_initializer(const ValueSymbol &value) const
  {
    return wire_initializer(value, am);
  }
  bool data_use(const Expression &) const;
  std::optional<exprt> gated_statement(
    statement_lowerert &,
    const ProceduralBlockSymbol &,
    const TimedStatement &) const;
  std::string gated_clock_enable(const Expression &) const;
};
} // namespace slang_to_ebmc
#endif
