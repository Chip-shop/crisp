#ifndef EBMC_SLANG_LOWERING_H
#define EBMC_SLANG_LOWERING_H

#include "slang_sva.h"

#include <functional>
#include <unordered_set>

namespace slang_to_ebmc
{
bool display_task(std::string_view);
bool formats_string(const CallExpression &);
bool severity_task(std::string_view);

/// The declared names and the clock of a module, for injected properties
struct slang_scopet
{
  std::map<std::string, std::string> declarations;
  std::set<std::string, std::less<>> nonconstant_initializers;
  std::map<std::string, bool> reset_levels;
  std::map<std::string, std::set<irep_idt>> reset_ports;
  std::string clock;
  std::optional<exprt> default_disable;
  bool shared_clock = false;
  bool mixed = false, disabled = false, invalid_default = false;
};
using slang_scopest = std::map<irep_idt, slang_scopet>;

/// Objects in this graph are elaborated occurrences. Equal syntax does not
/// imply equal port bindings, parameter values, or even equal generate arms.
struct slang_conet
{
  const indexed_designt &index;
  bool flat;
  std::unordered_set<const Symbol *> live, boundary;
  bool deferred = false;

  bool includes(const Symbol &, bool declaration) const;
};

struct slang_dependenciest
{
  indexed_designt index;
  std::unordered_map<const Symbol *, std::vector<const Symbol *>> dependencies;
  std::unordered_map<std::string, const Symbol *> signals, properties;
  std::vector<const InstanceSymbol *> instances;
  std::vector<const Symbol *> assumptions, procedural_checks;
  std::unordered_map<const Symbol *, std::vector<const Symbol *>> controls, sampling;
  std::unordered_set<const Symbol *> guarded;
  std::unordered_set<const Symbol *> opaque;
  bool supported = true, external_data = false;

  void build(const InstanceSymbol &);
  std::optional<slang_conet> select(const typed_frontend_queryt &, bool listing) const;
};

std::pair<std::string, std::set<std::string>>
injected_reads(const std::string &);

struct slang_requestt
{
  const slang_conet *cone;
  const std::string &reset;
  bool cli_cuts;
};

/// What inject() needs of an open design
struct slang_sessiont final : typed_frontend_sessiont
{
  bool strict;
  slang_scopest scopes;
  bool hierarchical;

  slang_sessiont(bool strict, slang_scopest scopes, bool hierarchical = false)
    : strict(strict), scopes(std::move(scopes)), hierarchical(hierarchical)
  {
  }
};

struct statement_lowerert
{
  lowering_contextt &ctx;
  module_contextt &current;
  procedure_statet &procedure;
  const type_lowerert &types;
  const expr_lowerert &exprs;
  sva_lowerert &sva;

  void latch_targets(
    const ProceduralBlockSymbol &,
    const Statement &,
    std::set<const ValueSymbol *> &) const;
  void process(const ProceduralBlockSymbol &p);
  void
  latch(const ProceduralBlockSymbol &, const std::map<irep_idt, irep_idt> &);
  void declare_subroutine(const SubroutineSymbol &sub, declaration_scratcht &);
  typet written_type(
    const syntax::DataTypeSyntax *,
    const ValueSymbol &) const;
  void subroutine_item(const SubroutineSymbol &sub);

private:
  friend class clock_passt;
  using bit_rangest = std::set<std::pair<uint64_t, uint64_t>>;
  static bool covers(const bit_rangest &, uint64_t first, uint64_t last);
  verilog_statementt diagnostic(const CallExpression &);
  verilog_statementt plusarg(const CallExpression &);
  verilog_statementt assignment(const Expression &e);
  verilog_statementt local_variable(const VariableSymbol &var, bool loop);
  verilog_statementt loop_body(const Statement &);
  verilog_statementt counted_loop(const Statement &);
  verilog_statementt
  while_loop(const Statement &, const Expression &, const Statement &);
  verilog_statementt for_loop(const ForLoopStatement &loop);
  verilog_statementt synthetic_block(const BlockStatement &, bool);
  verilog_statementt sequential_block(const BlockStatement &, bool);
  struct branchingt;
  verilog_statementt
  statement(const Statement &s, bool interface_scope = false);
  bool final_block(const Statement &, bool &checks) const;
  exprt event_term(const TimingControl &timing) const;
  exprt explicit_event(const TimedStatement &) const;
  void timed_initial(const ProceduralBlockSymbol &, const TimingControl &);
  verilog_statementt timed_body(const TimedStatement &);
  exprt legacy_event(const TimingControl &timing) const;
  void check_recursion(const SubroutineSymbol &sub) const;
  void check_subroutine_exit(SourceLocation at) const;
  static irep_idt local_lifetime(const VariableSymbol &var);
  std::string frame_suffix(const SubroutineSymbol &sub) const;
};

class loweringt
{
  lowering_contextt ctx;
  messaget message;
  slang_scopest *scopes = nullptr;
  std::map<const Symbol *, bool> shared_origins;
  analysis::AnalysisManager *analysis_manager = nullptr;
  const slang_conet *cone = nullptr;
  std::set<irep_idt> *abstract_symbols = nullptr;

  module_contextt current;
  procedure_statet procedure;
  assertion_statet assertions;

  // Components borrow these objects. Module changes reset their contents
  // in place so all references remain bound for the entire run.
  type_lowerert types{ctx, current.names};
  expr_lowerert exprs{ctx, current, procedure, assertions.samples, types};
  sva_lowerert sva{ctx, current, assertions, types, exprs};
  statement_lowerert rtl{ctx, current, procedure, types, exprs, sva};

  struct declaration_passt
  {
    declaration_scratcht &builder;
    module_typet type;
    std::vector<const InstanceSymbol *> children;
    // The clocked processes, each with the prefix of its scope
    std::vector<std::pair<const ProceduralBlockSymbol *, std::string>> clocked;
  };

  using modulet = std::pair<const InstanceSymbol *, module_typet>;

  void index_blocks(indexed_designt &);
  void mark_any(const ValueSymbol &, symbolt &, declaration_scratcht &);
  void declare_enum(const EnumType &, declaration_scratcht &);
  void declare_type_parameter(const TypeParameterSymbol &, declaration_scratcht &);
  void declare_typedef(const TypeAliasType &);
  void declare_package(const PackageSymbol &, declaration_scratcht &);
  void declare_unit_types(const InstanceSymbol &top, declaration_scratcht &);
  bool plain_nonansi_output(std::string_view name) const;
  void set_net_type(const NetSymbol &, const PortSymbol *, symbolt &);
  void declare_port(
    const ValueSymbol &,
    const PortSymbol &,
    symbolt &,
    module_typet::portst &) const;
  void set_parameter_value(const ParameterSymbol &, symbolt &) const;
  void declare_udp_one(const ValueSymbol &, const symbolt &);
  void
  declare(const ValueSymbol &s, const PortSymbol *port, declaration_passt &);
  std::map<const ProceduralBlockSymbol *, std::map<irep_idt, irep_idt>> latches;
  std::map<const ValueSymbol *, irep_idt> latch_storage;
  void declare_latch(const ProceduralBlockSymbol &);
  struct reset_collectort;
  void declare_reset(const ProceduralBlockSymbol &, declaration_scratcht &);
  void add_reset_target(
    const symbolt &,
    lowering_contextt::bit_boundst,
    lowering_contextt::reset_targett,
    lowering_contextt::reset_elementst &);
  void
  declare_clocked_parts(const ProceduralBlockSymbol &, const declaration_scratcht &);
  void parameter_item(const ParameterSymbol &parameter);
  void parameter_kind(std::string_view name, bool local);
  void declaration(
    const symbolt &symbol,
    const irep_idt &kind,
    const Expression *initializer,
    const syntax::SyntaxNode *parent,
    const syntax::DataTypeSyntax *written,
    bool redeclared = false,
    bool wire_port = false);
  void declaration_item(const ValueSymbol &s);
  void nonansi_port_declarations(const syntax::ModuleDeclarationSyntax &module);
  std::string instance_name(const InstanceSymbol &instance) const;
  irep_idt module_name(const InstanceSymbol &instance) const;
  void select_module(const InstanceSymbol &instance);
  void check_generate_loop(const GenerateBlockArraySymbol &loop) const;
  // Instances of one statement share a module item.
  using instance_groupst = std::map<const syntax::SyntaxNode *, std::size_t>;
  void checker_instance(const CheckerInstanceSymbol &, declaration_passt *);
  void generate_loop(const GenerateBlockArraySymbol &, declaration_passt *);
  bool nested_member(const Symbol &, const Scope &, declaration_passt *);
  void declare_member(const Symbol &, declaration_passt &);
  void multi_port(const MultiPortSymbol &);
  void continuous_assign(const ContinuousAssignSymbol &);
  void module_item(const Symbol &, const Scope &, instance_groupst &);
  void members(const Scope &scope, declaration_passt *declarations);
  void scoped_items(
    const Scope &scope,
    const std::string &name,
    declaration_passt *declarations);
  void declare_modules(
    const InstanceSymbol &instance,
    std::vector<modulet> &modules,
    declaration_scratcht &);
  void instance_parameters(
    const syntax::HierarchyInstantiationSyntax &syntax,
    const InstanceSymbol &instance,
    verilog_instt &inst);
  void instance_item(const InstanceSymbol &child, instance_groupst &groups);
  void
  primitive_item(const PrimitiveInstanceSymbol &gate, instance_groupst &groups);
  void lower_module(const InstanceSymbol &instance, module_typet mt);
  std::vector<modulet> build_index(
    declaration_scratcht &,
    const InstanceSymbol &top,
    const std::vector<std::string> &files);
  symbol_tablet
  lower_modules(std::vector<modulet> &, const std::function<bool()> &);
  void snapshot(const InstanceSymbol &);

public:
  loweringt(
    const driver::Driver &driver,
    const Compilation &c,
    message_handlert &m,
    bool strict,
    const declaration_scratcht &);
  loweringt(const loweringt &) = delete;

  void index_design(indexed_designt &, const InstanceSymbol &, std::string reset);

  static symbol_tablet run(
    const driver::Driver &driver,
    const Compilation &,
    message_handlert &,
    bool strict,
    bool inject,
    const InstanceSymbol &top,
    const std::vector<std::string> &files,
    const cmdlinet &,
    analysis::AnalysisManager &,
    verilog_elaborationt &,
    slang_scopest *,
    const clock_auditt &,
    const std::function<bool()> &native_retry,
    const slang_requestt * = nullptr);
  std::vector<verilog_assert_assume_cover_module_itemt> inject(
    const InstanceSymbol &,
    declaration_scratcht &,
    const irep_idt &,
    const irep_idt &,
    bool,
    symbol_tablet &,
    std::vector<irep_idt> &);
};
} // namespace slang_to_ebmc

#endif
