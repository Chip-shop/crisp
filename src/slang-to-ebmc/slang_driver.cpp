#include <ebmc/ebmc_error.h>
#include <slang/analysis/AnalysisManager.h>
#include <slang/diagnostics/AnalysisDiags.h>
#include <slang/diagnostics/DeclarationsDiags.h>
#include <slang/diagnostics/ExpressionsDiags.h>
#include <slang/diagnostics/ParserDiags.h>
#include <slang/diagnostics/TextDiagnosticClient.h>
#include <slang/diagnostics/TypesDiags.h>
#include <slang/parsing/ParserMetadata.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxRewriter.h>
#include <slang/syntax/SyntaxTree.h>
#include <verilog/top_level_modules.h>
#include <verilog/verilog_ebmc_language.h>

#include "slang_clock.h"
#include "slang_frontend.h"
#include "slang_lowering.h"
#include "slang_options.h"

#include <algorithm>
#include <filesystem>
#include <mutex>

namespace slang_to_ebmc
{
source_locationt location(const SourceManager &sources, SourceLocation loc)
{
  source_locationt result;
  if(loc)
  {
    const auto original = sources.getFullyOriginalLoc(loc);
    result.set_file(std::string(sources.getFileName(original)));
    result.set_line(sources.getLineNumber(original));
    result.set_column(sources.getColumnNumber(original));
  }
  return result;
}

namespace
{
// Tries the native front end on the design, without its messages
struct native_probet final : verilog_ebmc_languaget
{
  using verilog_ebmc_languaget::verilog_ebmc_languaget;

  bool accepts()
  {
    try
    {
      auto trees = parse();
      if(cmdline.isset('y') || cmdline.isset("libdir"))
        resolve_library_modules(trees);
      auto symbols = elaborate_compilation_units(trees);
      const auto libraries =
        cmdline.get_values('l').size() + cmdline.get_values("libfile").size();
      elaborate_module_hierarchy(
        trees, ::top_level_modules(trees, cmdline, libraries), symbols);
      return true;
    }
    catch(...)
    {
      return false;
    }
  }
};
} // namespace

[[noreturn]] void lowering_contextt::gap(
  SourceLocation at,
  std::string what,
  gap_kindt kind) const
{
  throw lowering_gapt{location(sources, at), std::move(what), kind};
}
} // namespace slang_to_ebmc

using namespace slang_to_ebmc;

// On a combinational design EBMC can check an invariant in every state
// without a sampling event. Match only the missing clock of its Boolean
// operand, never a general temporal property or a sampled function.
static bool clockless_invariant(const Diagnostic &d, Compilation &compilation)
{
  if(d.code != diag::AssertionNoClock || !d.symbol || d.ranges.size() != 1)
    return false;
  auto *process = d.symbol->as_if<ProceduralBlockSymbol>();
  if(!process || !process->isFromAssertion)
    return false;
  const auto tops = compilation.getRoot().topInstances;
  if(tops.size() != 1 || process->getParentScope() != &tops.front()->body)
    return false;
  const auto &scope = tops.front()->body;
  if(
    compilation.getDefaultDisable(scope) ||
    compilation.getDefaultClocking(scope))
    return false;
  for(const auto &member : scope.members())
  {
    if(
      member.kind == SymbolKind::Instance ||
      member.kind == SymbolKind::InstanceArray ||
      member.kind == SymbolKind::ClockingBlock ||
      member.kind == SymbolKind::GenerateBlock ||
      member.kind == SymbolKind::GenerateBlockArray)
      return false;
    if(auto *p = member.as_if<ProceduralBlockSymbol>())
    {
      auto *other = module_assertion(*p);
      if(!other || other->propertySpec.as_if<ClockingAssertionExpr>())
        return false;
    }
  }
  auto *stmt = module_assertion(*process);
  if(
    !stmt || stmt->ifFalse ||
    (stmt->ifTrue && stmt->ifTrue->kind != StatementKind::Empty) ||
    (stmt->assertionKind != AssertionKind::Assert &&
     stmt->assertionKind != AssertionKind::Assume))
    return false;
  auto *u = stmt->propertySpec.as_if<UnaryAssertionExpr>();
  if(!u || u->op != UnaryAssertionOperator::Always || u->range)
    return false;
  auto *s = state_predicate(u->expr);
  return s && s->syntax && s->syntax->sourceRange() == d.ranges.front();
}

// --slang-default-clock NAME may clock the unclocked properties of a
// single-module design whose only sampling event is posedge NAME, a 1-bit scalar
// input of the top: every timing control in the top is @(posedge NAME) (at least
// one); none outside it; no wait, clocking block, generate, instance, bind or
// nested declaration; no other declaration of NAME. Counts the events in
// WITNESSES, a plain identifier token NAME each.
static bool posedge_only(
  const syntax::SyntaxNode &node,
  std::string_view name,
  int *witnesses)
{
  using namespace syntax;
  using K = SyntaxKind;
  const auto k = node.kind;
  if(k == K::EventControlWithExpression && witnesses)
  {
    // slang wraps every @(...) event in parentheses (as slang_inject.cpp).
    const auto *e = node.as<EventControlWithExpressionSyntax>().expr.get();
    while(e->kind == K::ParenthesizedEventExpression)
      e = e->as<ParenthesizedEventExpressionSyntax>().expr.get();
    const auto *s = e->as_if<SignalEventExpressionSyntax>();
    const auto *id = s ? s->expr->as_if<IdentifierNameSyntax>() : nullptr;
    if(
      !id || s->edge.kind != parsing::TokenKind::PosEdgeKeyword ||
      s->iffClause || id->identifier.kind != parsing::TokenKind::Identifier ||
      id->identifier.rawText() != name || id->identifier.valueText() != name)
      return false;
    return ++*witnesses, true;
  }
  if(
    TimingControlSyntax::isKind(k) || k == K::WaitStatement ||
    k == K::WaitForkStatement || k == K::WaitOrderStatement ||
    k == K::ClockingDeclaration || k == K::DefaultClockingReference ||
    k == K::HierarchyInstantiation || k == K::CheckerInstantiation ||
    k == K::BindDirective || k == K::GenerateRegion || k == K::LoopGenerate ||
    k == K::IfGenerate || k == K::CaseGenerate || k == K::GenerateBlock ||
    ModuleDeclarationSyntax::isKind(k) || k == K::ClassDeclaration ||
    (k == K::AssertionItemPort &&
     node.as<AssertionItemPortSyntax>().name.valueText() == name) ||
    (k == K::Declarator &&
     node.as<DeclaratorSyntax>().name.valueText() == name))
    return false;
  if(k == K::ImplicitAnsiPort || k == K::PortDeclaration)
    return true;
  for(std::size_t i = 0; i < node.getChildCount(); ++i)
    if(const auto *c = node.childNode(i);
       c && !posedge_only(*c, name, witnesses))
      return false;
  return true;
}

static bool
default_clock_applies(Compilation &compilation, const std::string &name)
{
  const auto tops = compilation.getRoot().topInstances;
  if(tops.size() != 1 || compilation.getDefaultClocking(tops.front()->body))
    return false;
  const auto &body = tops.front()->body;
  const Symbol *clock = nullptr;
  for(const auto *port : body.getPortList())
    if(const auto *p = port->as_if<PortSymbol>())
      if(
        p->name == name && p->direction == ArgumentDirection::In &&
        !p->getInternalExpr())
        clock = p->internalSymbol;
  if(
    !clock || !clock->as_if<ValueSymbol>() ||
    !clock->as<ValueSymbol>().getType().isScalar())
    return false;
  // Witnesses (NAME becomes source text) only from the top module's own items;
  // other modules are not elaborated, anything else has no timing control.
  const auto *top = body.getDefinition().getSyntax();
  int witnesses = 0;
  for(const auto &tree : compilation.getSyntaxTrees())
    for(const auto *member :
        tree->root().as<syntax::CompilationUnitSyntax>().members)
      if(member == top)
      {
        for(const auto *item :
            member->as<syntax::ModuleDeclarationSyntax>().members)
          if(!posedge_only(*item, name, &witnesses))
            return false;
      }
      else if(
        member->kind != syntax::SyntaxKind::ModuleDeclaration &&
        !posedge_only(*member, name, nullptr))
        return false;
  return witnesses > 0;
}

namespace
{
// The source manager belongs to the driver. Rewritten syntax retains links
// to the original trees. Analysis and the index borrow from Compilation.
class slang_designt final : public typed_frontend_designt
{
public:
  cmdlinet cmd;
  std::unique_ptr<driver::Driver> driver;
  std::vector<std::shared_ptr<syntax::SyntaxTree>> originals;
  std::unique_ptr<Compilation> compilation;
  std::unique_ptr<analysis::AnalysisManager> analysis;
  clock_auditt audit;
  verilog_elaborationt header;
  slang_dependenciest graph;
  std::string reset;
  bool strict, inject;

  irep_idt top() const override
  {
    return verilog_root_module_identifier();
  }

  // Identical elaborated read and control roots in the same scope imply
  // the same driver traversal for any fixed cut list. Group only assertions,
  // never assumptions, covers or injected items.
  std::vector<std::vector<std::string>> groups;
  std::unordered_map<std::string, std::size_t> group_index;

  void index_groups()
  {
    if(!graph.supported || graph.external_data)
      return;
    using roots = std::set<const Symbol *>;
    using key = std::tuple<const Scope *, bool, roots, roots>;
    std::map<key, std::size_t> by_roots;
    for(const auto &[name, p] : graph.properties)
    {
      const auto *assertion = module_assertion(p->as<ProceduralBlockSymbol>());
      if(assertion->assertionKind != AssertionKind::Assert)
        continue;
      // Different history depths or temporal support can make lowering a
      // sibling fail. Share only stateless predicates on a common clock.
      const auto &spec = assertion->propertySpec;
      const auto *clock = spec.as_if<ClockingAssertionExpr>();
      const auto &timed = clock ? clock->expr : spec;
      const auto *guard = timed.as_if<DisableIffAssertionExpr>();
      if(guard && !reset_test(guard->condition, true) &&
         !reset_test(guard->condition, false))
        continue;
      const auto &body = guard ? guard->expr : timed;
      const auto *b = body.as_if<BinaryAssertionExpr>();
      if(!state_predicate(body) &&
         !(b && b->op == BinaryAssertionOperator::OverlappedImplication &&
           state_predicate(b->left) && state_predicate(b->right)))
        continue;
      const auto reads = [p](const auto &map)
      {
        roots result;
        if(const auto it = map.find(p); it != map.end())
          result.insert(it->second.begin(), it->second.end());
        return result;
      };
      const key k{
        p->getParentScope(), graph.guarded.contains(p),
        reads(graph.dependencies), reads(graph.controls)};
      const auto [it, added] = by_roots.emplace(k, groups.size());
      if(added)
        groups.emplace_back();
      group_index.emplace(name, it->second);
      groups[it->second].push_back(name);
    }
  }

  std::vector<std::string> property_group(const std::string &name) const override
  {
    if(const auto it = group_index.find(name); it != group_index.end())
      return groups[it->second];
    return {};
  }

  verilog_elaborationt lower(
    const typed_frontend_queryt &query,
    message_handlert &handler,
    std::unique_ptr<typed_frontend_sessiont> *session) const override
  {
    // The graph is read-only, but lowering also uses Slang's AST caches
    // and CBMC's process-wide string interner. Permit diagnostic callbacks
    // to re-enter this function. Parallel solvers need separate processes.
    static std::recursive_mutex lowering_mutex;
    const std::lock_guard guard{lowering_mutex};
    auto cone = graph.select(query, cmd.isset("show-properties"));
    for(;;)
    {
      try
      {
        auto result = header;
        slang_scopest scopes;
        const slang_requestt request{
          cone ? &*cone : nullptr, reset, query.cli_cuts};
        const bool snapshot = session && !header.semantics.multi_clock;
        result.symbol_table = loweringt::run(
          *driver,
          *compilation,
          handler,
          strict || header.semantics.multi_clock ||
            slang_requires_lowering(cmd),
          inject,
          *compilation->getRoot().topInstances.front(),
          cmd.args,
          cmd,
          *analysis,
          result,
          snapshot ? &scopes : nullptr,
          audit,
          [] { return false; },
          &request);
        // An omitted assertion may supply a host's only clock. Rebuild its
        // exact injection scope before accepting or rejecting the new item.
        const auto missing_clock = [&](const auto &entry)
        {
          if(!entry.second.clock.empty())
            return false;
          const auto &host = result.symbol_table.lookup_ref(entry.first);
          return std::ranges::any_of(query.inject, [&](const auto &item)
          { return item.module == host.base_name; });
        };
        if(cone && !query.inject.empty() &&
           std::ranges::any_of(scopes, missing_clock))
        {
          cone.reset();
          continue;
        }
        if(snapshot)
          *session = std::make_unique<slang_sessiont>(
            strict, std::move(scopes), graph.instances.size() > 1);
        if(cone)
          messaget(handler).status()
            << "Slang cone: " << result.abstract_symbols.size()
            << " boundary signals" << messaget::eom;
        return result;
      }
      catch(const lowering_gapt &e)
      {
        if(!cone)
          throw ebmc_errort{}.with_exit_code(2).with_location(e.location)
            << "slang frontend: " << e.construct << " not supported";
      }
      catch(const std::out_of_range &)
      {
        // A non-local lookup can require a declaration outside the cone.
        if(!cone)
          throw;
      }
      cone.reset();
    }
  }
};
} // namespace

// INJECT: the top module that gets the default clocking, in the one retry. That
// run returns nothing on any error or gap, and the original run resumes at its
// AssertionNoClock site: the outcome is exactly the one without the option.
static std::optional<verilog_elaborationt> elaborate(
  const cmdlinet &cmdline,
  message_handlert &handler,
  const std::optional<std::string> &inject,
  std::unique_ptr<typed_frontend_sessiont> *session,
  slang_designt *lazy = nullptr)
{
  const auto mode = slang_clock_mode(cmdline);
  const bool force_multi = mode == "multi";
  const bool four_state = cmdline.isset("four-state");
  if(
    (force_multi || four_state) &&
    (inject || cmdline.args.empty() ||
     (cmdline.get_value("frontend") != "slang" &&
      cmdline.get_value("frontend") != "slang-strict") ||
     cmdline.isset("slang-default-clock") || cmdline.isset("clock-aliases") ||
     cmdline.isset("clock-gate-contract") || (session && four_state) ||
     cmdline.get_values("top").size() + cmdline.get_values("module").size() >
       1))
    throw ebmc_errort{}.with_exit_code(2)
      << (force_multi ? "--slang-multi-clock" : "--four-state")
      << " requires Slang, one top and no clock options";
  if(
    cmdline.isset("clock-gate-start-reset") &&
    !cmdline.isset("clock-gate-contract"))
    throw ebmc_errort{}.with_exit_code(2)
      << "--clock-gate-start-reset requires --clock-gate-contract";
  if(cmdline.get_values("clock-gate-contract").size() > 1)
    throw ebmc_errort{}.with_exit_code(2) << "duplicate --clock-gate-contract";
  if(
    cmdline.isset("clock-gate-contract") &&
    (cmdline.isset("cutpoint") || cmdline.isset("reset") || cmdline.isset('p')))
    throw ebmc_errort{}.with_exit_code(2)
      << "--clock-gate-contract conflicts with --reset, --cutpoint and -p";
  const auto strict = cmdline.get_value("frontend") == "slang-strict";
  for(const auto *unsupported :
      {"preprocess",
       "show-parse",
       "show-modules",
       "modules-xml",
       "json-modules",
       "libdir",
       "libfile",
       "libext",
       "vl2smv-extensions",
       "warn-implicit-nets"})
    if(cmdline.isset(unsupported))
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend cannot honor --" << unsupported;
  if(cmdline.isset('y') || cmdline.isset('l'))
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend cannot honor -y or -l";

  const auto is_sv =
    cmdline.isset("systemverilog") ||
    std::filesystem::path(cmdline.args.front()).extension() == ".sv";
  for(const auto &file : cmdline.args)
    if(
      !cmdline.isset("systemverilog") &&
      (std::filesystem::path(file).extension() == ".sv") != is_sv)
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend requires one language standard across input files; "
           "use --systemverilog";

  auto driver_owner = std::make_unique<driver::Driver>();
  auto &driver = *driver_owner;
  driver.addStandardArgs();
  std::vector<std::string> args{
    "ebmc",
    "--single-unit",
    "--color-diagnostics=false",
    is_sv ? "--std=1800-2023" : "--std=1364-2005"};
  if(strict)
    args.emplace_back("-Werror");
  else
  {
    args.emplace_back("--allow-enum-literal-width-mismatch");
    args.emplace_back("--allow-use-before-declare");
  }
  // Unpacked element accesses keep their bounds check in four-state RTL.
  if(four_state)
    args.emplace_back("-Wno-error=index-oob");
  const auto append = [&](const auto &values, const char *option)
  {
    for(const auto &value : values)
    {
      args.emplace_back(option);
      args.push_back(value);
    }
  };
  append(cmdline.get_values('D'), "-D");
  append(cmdline.get_values("define"), "-D");
  append(cmdline.get_values('I'), "-I");
  append(cmdline.get_values("incdir"), "-I");
  append(
    cmdline.get_values(cmdline.isset("module") ? "module" : "top"), "--top");
  for(const auto &file : cmdline.args)
    args.push_back(std::filesystem::absolute(file).string());

  std::vector<const char *> argv;
  for(const auto &arg : args)
    argv.push_back(arg.c_str());
  if(
    !driver.parseCommandLine(int(argv.size()), argv.data()) ||
    !driver.processOptions())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not process input options";
  // Parse and analyze on the calling thread. A pool with one thread per core
  // reserves stack address space that a caller's RLIMIT_AS may not allow.
  driver.options.numThreads = 1;
  // Keep compatibility modes narrow: allow only unambiguous relaxed diagnostics
  // and the compatibility flags without accepting conflicting drivers.
  // An indexed part-select wider than its vector has a defined value: the
  // bits outside the vector read as x, and writes to them have no effect.
  if(!strict)
    for(auto code : {diag::DeclarationsAtStart, diag::RangeWidthOOB})
      driver.diagEngine.setBaselineSeverity(code, DiagnosticSeverity::Warning);
  // A port drive can share a net with other drivers. Variables and
  // unresolved nets retain Slang's separate assignment diagnostics.
  if(four_state)
    for(auto code : {diag::InputPortCoercion, diag::OutputPortCoercion})
      driver.diagEngine.setBaselineSeverity(code, DiagnosticSeverity::Ignored);
  // Accept clocked legacy checker processes as an extension. The lowering
  // pass requires a single sampling edge for each such process.
  driver.diagEngine.setBaselineSeverity(
    diag::AlwaysInChecker, DiagnosticSeverity::Ignored);
  if(!driver.parseAllSources())
    throw ebmc_errort{}.with_exit_code(2)
      << "slang frontend could not read the input files";
  const auto clock_name = cmdline.get_value("slang-default-clock");
  struct rewritert : syntax::SyntaxRewriter<rewritert>
  {
    std::string_view top;
    std::string text;
    void handle(const syntax::ModuleDeclarationSyntax &module)
    {
      if(module.header->name.valueText() == top)
        insertAtFront(module.members, parse(text));
    }
  };
  const auto top_of = [&](syntax::SyntaxTree &tree)
  {
    syntax::ModuleDeclarationSyntax *top = nullptr;
    for(auto *member : tree.root().as<syntax::CompilationUnitSyntax>().members)
      if(auto *m = member->as_if<syntax::ModuleDeclarationSyntax>();
         m && m->header->name.valueText() == *inject)
        top = m;
    return top;
  };
  // The rewritten tree's nodes are shallow clones whose parent and preview
  // links stay in the original tree: it lives as long as this run.
  std::vector<std::shared_ptr<syntax::SyntaxTree>> originals;
  for(auto &tree : driver.syntaxTrees)
    if(inject && top_of(*tree))
    {
      originals.push_back(tree);
      rewritert rewriter;
      rewriter.top = *inject;
      rewriter.text = "default clocking __ebmc_slang_default_clock @(posedge " +
                      clock_name + "); endclocking\n";
      tree = rewriter.transform(tree);
      // The transform drops the parse diagnostics (DeclarationsAtStart).
      tree->diagnostics() = originals.back()->diagnostics();
      // The inserted node keeps the parent of its temporary tree.
      auto *top = top_of(*tree);
      top->members[0]->parent = top;
    }
  auto compilation = driver.createCompilation();
  // Inspect the compilation diagnostics, including any beyond the reporting
  // limit. Native EBMC can retry the generate step limit and, when it is
  // allowed to read them, constant out-of-range selects.
  const auto &collected = compilation->getAllDiagnostics();
  messaget message(handler);
  // The injected clock may only remove the AssertionNoClock errors.
  if(
    inject && (compilation->hasFatalErrors() ||
               std::any_of(
                 collected.begin(),
                 collected.end(),
                 [&](const Diagnostic &d)
                 {
                   return driver.diagEngine.getSeverity(d.code, d.location) >=
                          DiagnosticSeverity::Error;
                 })))
    return {};
  const bool oob_read = cmdline.isset("allow-constant-oob-read");
  // Relaxed mode passes --allow-enum-literal-width-mismatch, so fitting
  // mismatched-width literals lower directly and only out-of-range / overflow
  // enum diagnostics reach this fallback check.
  const auto is_enum_range = [](DiagCode code)
  {
    return code == diag::EnumValueOutOfRange ||
           code == diag::EnumValueOverflow;
  };
  const auto eligible = [&](DiagCode code)
  {
    return code == diag::MaxGenerateStepsExceeded || is_enum_range(code) ||
           (oob_read && (code == diag::IndexOOB || code == diag::RangeOOB));
  };
  // Decide before driver analysis and any native retry. Alias proofs and
  // gate contracts have their own single-clock validation.
  clock_auditt audit;
  if(
    !force_multi && !compilation->hasFatalErrors() &&
    !cmdline.isset("clock-aliases") && !cmdline.isset("clock-gate-contract"))
    audit = audit_clock_domains(*compilation);
  const bool detected = mode == "auto" &&
                        audit.domain() != clock_auditt::domaint::single &&
                        compilation->getRoot().topInstances.size() == 1;
  const bool multi_clock = force_multi || detected;
  const bool required = lazy || multi_clock || slang_requires_lowering(cmdline);
  if(detected)
  {
    auto &status = message.status();
    if(audit.clocks.size() > 1)
      status << "slang frontend: multiple clock edges ("
             << audit.clocks[0].label << ", " << audit.clocks[1].label << ')';
    else
    {
      status.source_location =
        location(driver.sourceManager, audit.unresolved->first);
      status << "slang frontend: " << audit.unresolved->second;
    }
    status << ", using event-slot mode" << messaget::eom;
  }
  // Slot zero establishes the initialized image before any FF edge.
  if(!strict || multi_clock)
    driver.options
      .analysisFlags[analysis::AnalysisFlags::AllowInitialAlwaysFFDrivers] =
      true;

  // A native retry drops event controls too. Check the clocks after
  // existing errors and retry hazards, before either frontend can proceed.
  const auto check_edges = [&]
  {
    if(!multi_clock)
      audit.require_single(driver.sourceManager);
  };
  // Native EBMC clocks a gated register in every cycle, and ignores
  // $value$plusargs.
  const auto native_misreads = [&]
  {
    bool found = !audit.gates.clocks.empty();
    if(!found)
      compilation->getRoot().visit(makeVisitor(
        [&](auto &v, const CallExpression &call)
        {
          found |= call.isSystemCall() &&
                   call.getSubroutineName() == "$value$plusargs";
          v.visitDefault(call);
        }));
    return found;
  };
  const auto check_native = [&]
  {
    check_edges();
    if(native_misreads())
      throw ebmc_errort{}.with_exit_code(2)
        << "slang frontend: --frontend ebmc cannot check a design with clock "
           "gates or $value$plusargs";
  };
  // Classify by the driver's effective severity: slang counts issued errors
  // by default severity, which misses the promoted out-of-range warnings.
  if(
    !required && !strict && !driver.diagEngine.getNumErrors() &&
    !compilation->hasFatalErrors())
  {
    SourceLocation limit, oob, enum_range;
    bool other = false;
    for(const auto &d : collected)
    {
      if(
        driver.diagEngine.getSeverity(d.code, d.location) <
        DiagnosticSeverity::Error)
        continue;
      if(!eligible(d.code))
      {
        other = true;
        break;
      }
      auto &at = d.code == diag::MaxGenerateStepsExceeded ? limit
                 : is_enum_range(d.code)                  ? enum_range
                                                          : oob;
      if(!at)
        at = d.location;
    }
    // Only a constant read of a packed vector is eligible: each out-of-range
    // diagnostic must lie in such a select and in no write or unpacked select.
    // Writes include assignment targets, ++/--, non-input ports, procedural
    // assign/force/deassign/release, net aliases, clocking variables and every
    // system call argument.
    if(!other && oob)
    {
      std::vector<SourceRange> reads, blocked;
      bool lvalue = false;
      const auto as = [&](bool write, const Expression &e, auto &v)
      {
        const bool outer = lvalue;
        lvalue = write;
        e.visit(v);
        lvalue = outer;
      };
      // The type selected FROM decides: a packed (integral) value is read.
      const auto select = [&](const auto &s, auto &v)
      {
        (lvalue || !s.value().type->isIntegral() ? blocked : reads)
          .push_back(s.sourceRange);
        v.visitDefault(s);
      };
      auto visitor = makeVisitor(
        [&](auto &v, const AssignmentExpression &a)
        {
          as(true, a.left(), v);
          as(false, a.right(), v);
        },
        [&](auto &v, const UnaryExpression &u)
        {
          using U = UnaryOperator;
          const bool step =
            u.op == U::Preincrement || u.op == U::Predecrement ||
            u.op == U::Postincrement || u.op == U::Postdecrement;
          as(lvalue || step, u.operand(), v);
        },
        [&](auto &v, const ElementSelectExpression &s) { select(s, v); },
        [&](auto &v, const RangeSelectExpression &s) { select(s, v); },
        [&](auto &v, const CallExpression &c)
        {
          // User output arguments bind as assignments; system calls may
          // write any argument.
          if(!c.isSystemCall())
            return v.visitDefault(c);
          for(const auto *a : c.arguments())
            as(true, *a, v);
        },
        [&](auto &v, const ClockVarSymbol &c)
        {
          if(const auto *init = c.getInitializer())
            as(true, *init, v);
        },
        [&](auto &v, const ProceduralAssignStatement &s)
        { as(true, s.assignment, v); },
        [&](auto &v, const ProceduralDeassignStatement &s)
        { as(true, s.lvalue, v); },
        [&](auto &v, const NetAliasSymbol &alias)
        {
          for(const auto *e : alias.getNetReferences())
            as(true, *e, v);
        },
        [&](auto &v, const InstanceSymbol &instance)
        {
          for(const auto *c : instance.getPortConnections())
            if(const auto *e = c->getExpression())
            {
              const auto *port = c->port.as_if<PortSymbol>();
              as(!port || port->direction != ArgumentDirection::In, *e, v);
            }
          v.visitDefault(instance);
        });
      compilation->getRoot().visit(visitor);
      const auto in =
        [](const std::vector<SourceRange> &ranges, SourceLocation l)
      {
        return std::any_of(
          ranges.begin(),
          ranges.end(),
          [&](const SourceRange &r)
          {
            return r.start().buffer() == l.buffer() &&
                   r.start().offset() <= l.offset() &&
                   l.offset() < r.end().offset();
          });
      };
      for(const auto &d : collected)
        if(
          (d.code == diag::IndexOOB || d.code == diag::RangeOOB) &&
          (!in(reads, d.location) || in(blocked, d.location)))
          other = true;
    }
    // A complete compilation is analyzed first: its errors stay fatal.
    if(!other && (oob || enum_range) && !limit)
    {
      analysis::AnalysisManager analysis(
        driver.getAnalysisOptions(), driver.threadPool);
      compilation->freeze();
      analysis.analyze(*compilation);
      compilation->unfreeze();
      for(const auto &d : analysis.getDiagnostics())
        other |= !clockless_invariant(d, *compilation) &&
                 driver.diagEngine.getSeverity(d.code, d.location) >=
                   DiagnosticSeverity::Error;
    }
    if(!other && (limit || oob || enum_range))
    {
      if(limit)
      {
        // Native elaborates the iterations beyond the limit as well, so
        // audit their clocks too.
        driver.options.maxGenerateSteps = 1u << 20;
        const auto full = driver.createCompilation();
        const auto &rest = full->getAllDiagnostics();
        if(std::any_of(
             rest.begin(),
             rest.end(),
             [](const Diagnostic &d)
             { return d.code == diag::MaxGenerateStepsExceeded; }))
          throw ebmc_errort{}.with_exit_code(2).with_location(
            location(driver.sourceManager, limit))
            << "slang frontend: generate loop beyond the clock audit not "
               "supported";
        audit = audit_clock_domains(*full);
      }
      check_native();
      check_assertion_bindings(
        *compilation,
        driver.sourceManager,
        limit ? assertion_checkt::incomplete : assertion_checkt::retry,
        message);
      // Report independent warnings once. Do not issue the retried errors
      // themselves, which would also suppress later diagnostics.
      for(const auto &d : collected)
        if(!eligible(d.code))
          driver.diagEngine.issue(d);
      const auto warnings = driver.textDiagClient->getString();
      if(!warnings.empty())
        message.warning() << warnings << messaget::eom;
      auto &warning = message.warning();
      warning.source_location =
        location(driver.sourceManager, limit ? limit : oob ? oob : enum_range);
      if(limit)
        warning << "slang frontend: maximum generate step limit exceeded "
                   "(MaxGenerateStepsExceeded); using --frontend ebmc for this "
                   "design";
      else if(oob)
        warning << "slang frontend: constant out-of-range select "
                   "(IndexOOB/RangeOOB); using --frontend ebmc for this design";
      else
        warning << "slang frontend: enum value out of range or overflow "
                   "(EnumValueOutOfRange/EnumValueOverflow); using --frontend "
                   "ebmc for this design";
      warning << messaget::eom;
      return {};
    }
  }
  driver.reportCompilation(*compilation, true);
  if(compilation->hasFatalErrors())
    throw ebmc_errort{}.with_exit_code(2)
      << driver.textDiagClient->getString()
      << "slang frontend: incomplete diagnostic collection";
  // Keep driver information alive for the optional clock proof.
  auto analysis_owner = std::make_unique<analysis::AnalysisManager>(
    driver.getAnalysisOptions(), driver.threadPool);
  auto &analysis = *analysis_owner;
  if(driver.diagEngine.getNumErrors() == 0)
  {
    compilation->freeze();
    analysis.analyze(*compilation);
    compilation->unfreeze();
    // Native reads an unclocked property once per transition. When it is the
    // only analysis error, relaxed mode runs the whole design natively.
    const auto analyzed = analysis.getDiagnostics();
    const Diagnostic *unclocked = nullptr;
    bool other = false;
    for(const auto &d : analyzed)
      if(
        !clockless_invariant(d, *compilation) &&
        driver.diagEngine.getSeverity(d.code, d.location) >=
          DiagnosticSeverity::Error)
      {
        if(d.code != diag::AssertionNoClock)
          other = true;
        else if(!unclocked)
          unclocked = &d;
      }
    if(inject && (other || unclocked))
      return {};
    if(
      !inject && !clock_name.empty() && !other && unclocked &&
      default_clock_applies(*compilation, clock_name))
      try
      {
        if(
          auto result = elaborate(
            cmdline,
            handler,
            std::string(compilation->getRoot().topInstances.front()->name),
            session,
            lazy))
          return result;
      }
      catch(const ebmc_errort &)
      {
      }
    const bool fallback = !required && !strict && !other && unclocked;
    for(const auto &d : analyzed)
      if(
        !clockless_invariant(d, *compilation) &&
        !(fallback && d.code == diag::AssertionNoClock))
        driver.diagEngine.issue(d);
    if(fallback)
    {
      check_assertion_bindings(
        *compilation, driver.sourceManager, assertion_checkt::retry, message);
      check_native();
      const auto warnings = driver.textDiagClient->getString();
      if(!warnings.empty())
        message.warning() << warnings << messaget::eom;
      auto &warning = message.warning();
      warning.source_location =
        location(driver.sourceManager, unclocked->location);
      warning << "slang frontend: property without a clocking event "
                 "(AssertionNoClock); using --frontend ebmc for this design"
              << messaget::eom;
      return {};
    }
  }
  const auto diagnostics = driver.textDiagClient->getString();
  if(driver.diagEngine.getNumErrors() != 0)
    throw ebmc_errort{}.with_exit_code(2) << diagnostics;
  // An injected run reports its warnings only once its lowering succeeded: a
  // retry of the original would otherwise report them twice.
  if(!diagnostics.empty() && !inject)
    message.warning() << diagnostics << messaget::eom;

  check_assertion_bindings(
    *compilation, driver.sourceManager, assertion_checkt::elaborated, message);
  try
  {
    const auto tops = compilation->getRoot().topInstances;
    if(tops.size() != 1)
      throw lowering_gapt{{}, "multiple top modules"};
    verilog_elaborationt result;
    result.semantics.multi_clock = multi_clock;
    result.semantics.four_state = four_state;
    if(four_state && !multi_clock && !audit.single_clock())
      throw lowering_gapt{
        location(
          driver.sourceManager,
          audit.unrecognized ? audit.unrecognized_at
                             : audit.clocks.back().location),
        "mixed or derived clocks with --four-state without "
        "--slang-multi-clock"};
    // Native parsing interns module identifiers in source order. Irep maps
    // use that order when printing the elaborated bind targets.
    for(const auto &tree : compilation->getSyntaxTrees())
      for(const auto *member :
          tree->root().as<syntax::CompilationUnitSyntax>().members)
        if(
          const auto *module = member->as_if<syntax::ModuleDeclarationSyntax>())
          result.module_standard.emplace(
            std::string(module->header->name.valueText()),
            is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV);
    result.top_module = std::string(tops.front()->name);
    result.top_standard = result.transition_standard =
      is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005_SMV;

    if(lazy)
    {
      check_edges();
      lazy->reset = slang_reset(cmdline);
      auto &graph = lazy->graph;
      graph.supported = !multi_clock && !four_state && !inject &&
                        !slang_requires_lowering(cmdline) &&
                        audit.gates.clocks.empty() &&
                        cmdline.get_value("undriven") != "const" &&
                        compilation->getDefaultDisableMap().empty();
      if(graph.supported)
      {
        auto &index = graph.index;
        index.derived_resets = audit.resets;
        index.input_origins = audit.aliases;
        declaration_scratcht scratch{&index};
        loweringt lowering{driver, *compilation, handler, strict, scratch};
        lowering.index_design(index, *tops.front(), lazy->reset);
        // EBMC can add an arbitrary reset expression after lowering. If it
        // is more than a top input, its dependencies may include hidden RTL.
        if(!lazy->reset.empty() && index.reset_levels.empty())
          graph.supported = false;
        else
          graph.build(*tops.front());
      }
      lazy->index_groups();
      lazy->cmd = cmdline;
      lazy->strict = strict;
      lazy->inject = inject.has_value();
      lazy->header = result;
      lazy->driver = std::move(driver_owner);
      lazy->originals = std::move(originals);
      lazy->compilation = std::move(compilation);
      lazy->analysis = std::move(analysis_owner);
      lazy->audit = std::move(audit);
      return result;
    }

    // Whether native EBMC may and can check this design as a whole
    const auto native_retry = [&]
    {
      null_message_handlert quiet;
      messaget ignored{quiet};
      try
      {
        check_assertion_bindings(
          *compilation, driver.sourceManager, assertion_checkt::retry, ignored);
        check_native();
      }
      catch(const ebmc_errort &)
      {
        return false;
      }
      return native_probet{cmdline, quiet}.accepts();
    };
    slang_scopest scopes;
    result.symbol_table = loweringt::run(
      driver,
      *compilation,
      handler,
      strict || required,
      inject.has_value(),
      *tops.front(),
      cmdline.args,
      cmdline,
      analysis,
      result,
      session && !multi_clock ? &scopes : nullptr,
      audit,
      native_retry);
    // A module-local cycle check can miss different origins in siblings.
    check_edges();
    if(result.clock_gate)
      message.status() << "w4-env1-env2.v1 ENV1 "
                       << result.clock_gate->test << "=0 | ENV2 "
                       << result.clock_gate->reset_n
                       << " at least two low samples"
                       << (result.clock_gate->start_reset
                             ? " | initial low required"
                             : "")
                       << messaget::eom;
    if(session && !multi_clock)
      *session = std::make_unique<slang_sessiont>(strict, std::move(scopes));
    if(inject)
    {
      if(!diagnostics.empty())
        message.warning() << diagnostics << messaget::eom;
      message.status() << "slang frontend: unclocked properties use default "
                          "clocking @(posedge "
                       << clock_name << ") (--slang-default-clock)"
                       << messaget::eom;
    }
    return result;
  }
  catch(const lowering_gapt &e)
  {
    if(inject)
      return {};
    // Native would check the design without the clock that was rejected here.
    if(
      strict || required || e.kind == gap_kindt::timing || native_misreads())
      throw ebmc_errort{}.with_exit_code(2).with_location(e.location)
        << "slang frontend: " << e.construct << " not supported";
    check_assertion_bindings(
      *compilation, driver.sourceManager, assertion_checkt::retry, message);
    check_native();
    auto &warning = message.warning();
    warning.source_location = e.location;
    warning << "slang frontend: " << e.construct << " at "
            << e.location.get_file() << ':' << e.location.get_line()
            << " not supported; using --frontend ebmc for this design"
            << messaget::eom;
    return {};
  }
}

std::optional<verilog_elaborationt>
slang_elaborate(const cmdlinet &cmdline, message_handlert &handler)
{
  return elaborate(cmdline, handler, std::nullopt, nullptr);
}

std::optional<verilog_elaborationt> slang_frontendt::elaborate(
  const cmdlinet &cmdline,
  message_handlert &handler,
  std::unique_ptr<typed_frontend_sessiont> *session)
{
  return ::elaborate(cmdline, handler, std::nullopt, session);
}

std::unique_ptr<typed_frontend_designt> slang_frontendt::open_lazy(
  const cmdlinet &cmdline,
  message_handlert &handler)
{
  auto design = std::make_unique<slang_designt>();
  if(!::elaborate(cmdline, handler, std::nullopt, nullptr, design.get()))
    throw ebmc_errort{}.with_exit_code(2) << "Slang elaboration failed";
  return design;
}
