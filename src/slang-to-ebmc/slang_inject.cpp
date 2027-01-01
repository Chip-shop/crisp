#include <slang/analysis/AnalysisManager.h>
#include <slang/ast/EvalContext.h>
#include <slang/diagnostics/TextDiagnosticClient.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxFacts.h>
#include <slang/syntax/SyntaxTree.h>
#include <ebmc/transition_system.h>
#include <util/cmdline.h>
#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_rtl.h>
#include <verilog/verilog_transition_relation.h>

#include "slang_lowering.h"

using namespace slang_to_ebmc;
using namespace slang::syntax;

namespace
{
[[noreturn]] void refuse(std::string reason)
{
  throw verilog_injection_unsupportedt{std::move(reason)};
}

// The relative path of plain identifiers joined by dots, or empty.
std::string child_path(const NameSyntax &name)
{
  const auto token = name.getFirstToken();
  if(name.kind == SyntaxKind::IdentifierName)
    return token.kind == parsing::TokenKind::Identifier
             ? std::string(token.rawText())
             : "";
  const auto *path = name.as_if<ScopedNameSyntax>();
  if(!path || path->separator.rawText() != ".")
    return "";
  const auto left = child_path(*path->left), right = child_path(*path->right);
  return left.empty() || right.empty() || right.find('.') != std::string::npos
           ? ""
           : left + "." + right;
}

// Parse each item separately before combining it with any other text.
// Only ordinary integral names may cross the frozen instance boundary.
struct itemt
{
  std::set<std::string> names;
  std::string label, clock, source;
  std::vector<SourceRange> paths;
  bool disable = false, call = false;
  // Monitor state before the property: its text, the names it declares and
  // the names it reads. It may assign only what it declares.
  std::string state;
  std::set<std::string, std::less<>> locals;
  std::set<std::string> reads;

  // The proxy needs declarations before slang can bind the item. Collect
  // ordinary frozen names, including names in select bounds.
  void collect(const SyntaxNode &node)
  {
    using K = SyntaxKind;
    if(auto *path = node.as_if<ScopedNameSyntax>())
    {
      // A read below the instance becomes one escaped proxy identifier. Its
      // valueText is the relative path used by the frozen symbol table.
      const auto name = child_path(*path);
      if(name.empty())
        refuse("expected a simple child signal");
      names.emplace(name);
      paths.push_back(path->sourceRange());
      return;
    }
    if(node.kind == K::SystemName)
    {
      // Do not bind potentially stateful system calls in a frozen design.
      // The shared lowerer decides support for each read-only call.
      if(
        system_function(node.getFirstToken().rawText()) ==
        system_functiont::unknown)
        refuse("system call in injected property");
      call = true;
    }
    else if(
      node.kind == K::IdentifierName || node.kind == K::IdentifierSelectName)
    {
      const auto token = node.getFirstToken();
      if(
        token.kind != parsing::TokenKind::Identifier ||
        token.rawText() != token.valueText())
        refuse("expected a simple signal name");
      names.emplace(token.valueText());
    }
    // No other scope or write target exists in the proxy. Reject writes
    // before binding to retain the injection diagnostic even in dead arms.
    else if(
      node.as_if<NameSyntax>() ||
      SyntaxFacts::isAssignmentOperator(node.kind) ||
      ((node.as_if<PrefixUnaryExpressionSyntax>() ||
        node.as_if<PostfixUnaryExpressionSyntax>()) &&
       OpInfo::isLValue(OpInfo::getUnary(node.kind))))
      refuse(
        "unsupported injected expression " + std::string(toString(node.kind)));
    // No nested event may change the checked clock. Attributes and match
    // actions could affect the design, which injection cannot modify.
    if(
      node.kind == K::ClockingSequenceExpr ||
      node.kind == K::ClockingPropertyExpr ||
      node.as_if<TimingControlSyntax>() || node.kind == K::SequenceMatchList ||
      node.kind == K::AttributeInstance)
      refuse(
        "unsupported injected property " + std::string(toString(node.kind)));
    for(uint32_t i = 0; i < node.getChildCount(); ++i)
      if(const auto *child = node.childNode(i))
        collect(*child);
  }

  // The signal of a single unqualified posedge event
  static const ExpressionSyntax *posedge(const TimingControlSyntax *clocking)
  {
    auto *timing =
      clocking ? clocking->as_if<EventControlWithExpressionSyntax>() : nullptr;
    const auto *event = timing ? timing->expr.get() : nullptr;
    while(event && event->kind == SyntaxKind::ParenthesizedEventExpression)
      event = event->as<ParenthesizedEventExpressionSyntax>().expr.get();
    auto *edge = event ? event->as_if<SignalEventExpressionSyntax>() : nullptr;
    if(
      !edge || edge->edge.rawText() != "posedge" || edge->iffClause ||
      edge->expr->kind != SyntaxKind::IdentifierName)
      refuse("expected a single posedge signal");
    return edge->expr;
  }

  // Statements and declarations of monitor state read like a property. An
  // assignment needs a declared target, also in a dead arm.
  void assign(const SyntaxNode &node)
  {
    using K = SyntaxKind;
    if(auto *stmt = node.as_if<StatementSyntax>())
    {
      if(stmt->label ||
         (node.kind != K::ExpressionStatement &&
          node.kind != K::ConditionalStatement &&
          node.kind != K::SequentialBlockStatement))
        refuse("unsupported injected statement " + std::string(toString(node.kind)));
      if(auto *block = node.as_if<BlockStatementSyntax>())
      {
        if(block->blockName)
          refuse("named block in injected state");
        for(auto *item : block->items)
          if(!item->as_if<StatementSyntax>())
            refuse("local declaration in injected block");
      }
    }
    if(
      node.kind == K::AssignmentExpression ||
      node.kind == K::NonblockingAssignmentExpression)
    {
      const auto &write = node.as<BinaryExpressionSyntax>();
      if(
        write.left->kind != K::IdentifierName ||
        !locals.contains(write.left->getFirstToken().valueText()))
        refuse("injected state may assign only what it declares");
      collect(*write.right);
    }
    else if(node.as_if<ExpressionSyntax>())
      collect(node);
    else if(
      node.as_if<TimingControlSyntax>() || node.kind == K::AttributeInstance)
      refuse("unsupported injected state " + std::string(toString(node.kind)));
    else
      for(uint32_t i = 0; i < node.getChildCount(); ++i)
        if(const auto *child = node.childNode(i))
          assign(*child);
  }

  // Only variables, wires, their continuous assignments and processes on
  // the property clock. No other item can be confined to fresh names.
  void declare(const MemberSyntax &member)
  {
    using K = SyntaxKind;
    const auto fresh = [&](const auto &declarators)
    {
      for(const auto *d : declarators)
        if(d->name.rawText() != d->name.valueText())
          refuse("expected a simple signal name");
        else
          locals.emplace(d->name.valueText());
    };
    const auto *net = member.as_if<NetDeclarationSyntax>();
    if(auto *data = member.as_if<DataDeclarationSyntax>())
      fresh(data->declarators);
    else if(net && net->netType.rawText() == "wire" && !net->strength)
      fresh(net->declarators);
    else if(member.kind == K::AlwaysBlock || member.kind == K::AlwaysFFBlock)
    {
      const auto *timed = member.as<ProceduralBlockSyntax>()
                            .statement->as_if<TimingControlStatementSyntax>();
      const auto *edge = posedge(timed ? timed->timingControl.get() : nullptr);
      if(edge->getFirstToken().valueText() != clock)
        refuse("conflicting injection clock");
      if(!member.attributes.empty() || !timed->attributes.empty())
        refuse("unsupported injected state AttributeInstance");
      collect(*edge);
      return assign(*timed->statement);
    }
    else if(member.kind != K::ContinuousAssign)
      refuse("unsupported injected item " + std::string(toString(member.kind)));
    assign(member);
  }

  explicit itemt(const std::string &text)
  {
    // Preprocessing cannot be replayed without the original source context.
    if(text.find('`') != std::string::npos)
      refuse("compiler directive or macro in injection");
    SourceManager sources;
    const std::string prefix = "module __item;\n";
    source = prefix + text + "\nendmodule\n";
    auto tree = SyntaxTree::fromFileInMemory(source, sources);
    auto &units = tree->root().as<CompilationUnitSyntax>().members;
    auto *m =
      units.size() == 1 ? units[0]->as_if<ModuleDeclarationSyntax>() : nullptr;
    auto *member = m && !m->members.empty()
                     ? m->members.back()->as_if<ConcurrentAssertionMemberSyntax>()
                     : nullptr;
    if(!member || !tree->diagnostics().empty() || !member->attributes.empty())
      refuse("expected a single labeled concurrent property");
    // A single label identifies the new property. No action block may
    // execute in the frozen design, even if lowering rejects the property.
    const auto &stmt = *member->statement;
    if(
      !stmt.label ||
      (stmt.kind != SyntaxKind::CoverPropertyStatement &&
       stmt.kind != SyntaxKind::AssertPropertyStatement &&
       stmt.kind != SyntaxKind::AssumePropertyStatement) ||
      !stmt.attributes.empty() || stmt.action->elseClause ||
      !stmt.action->statement ||
      stmt.action->statement->kind != SyntaxKind::EmptyStatement)
      refuse("expected a labeled property without actions");
    label = stmt.label->name.valueText();
    const auto &spec = *stmt.propertySpec;
    disable = spec.disable != nullptr;
    // Require an explicit, unqualified posedge before comparing it to
    // each instance's recorded clock. The proxy has no default clock.
    const auto *edge = posedge(spec.clocking);
    clock = edge->getFirstToken().valueText();
    for(size_t i = 0; i + 1 < m->members.size(); ++i)
      declare(*m->members[i]);
    // A port of the monitor has no history before the first clock.
    if(call)
      refuse("system call in injected state");
    std::swap(names, reads);
    collect(*edge);
    if(spec.disable)
      collect(*spec.disable);
    collect(*spec.expr);
    source.resize(prefix.size() + text.size());
    // The state ends where the property starts, also after the rewrite.
    auto cut = member->sourceRange().start().offset();
    for(auto it = paths.rbegin(); it != paths.rend(); ++it)
    {
      auto pos = it->start().offset();
      auto length = it->end().offset() - pos;
      auto name = source.substr(pos, length);
      if(!names.count(name) && !reads.count(name))
        refuse("expected a simple child signal");
      source.replace(pos, length, "\\" + name + " ");
      if(pos < cut)
        cut += 2;
    }
    if(m->members.size() > 1)
      state = source.substr(prefix.size(), cut - prefix.size());
    source.erase(0, cut);
  }
};

// Request-local text, bound without the sources of the open design
struct boundt
{
  driver::Driver driver;
  std::unique_ptr<Compilation> compilation;
  std::unique_ptr<analysis::AnalysisManager> analysis;
  const InstanceSymbol *top = nullptr;

  boundt(const std::string &source, bool strict, message_handlert &handler)
  {
    driver.addStandardArgs();
    driver.sourceLoader.addBuffer(
      driver.sourceManager.assignText("injected.sv", source));
    const char *args[] = {
      "ebmc",
      "--single-unit",
      "--color-diagnostics=false",
      "--std=1800-2023",
      "-Werror"};
    if(
      !driver.parseCommandLine(strict ? 5 : 4, args) ||
      !driver.processOptions())
      refuse("cannot parse injected property");
    // One thread, as in the main driver: no pool under a caller's RLIMIT_AS.
    driver.options.numThreads = 1;
    if(!driver.parseAllSources())
      refuse("cannot parse injected property");
    compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, true);
    if(!driver.diagEngine.getNumErrors() && !compilation->hasFatalErrors())
      analysis = driver.runAnalysis(*compilation);
    const auto diagnostics = driver.textDiagClient->getString();
    if(driver.diagEngine.getNumErrors() || compilation->hasFatalErrors())
      refuse("injected property diagnostic " + diagnostics);
    if(!diagnostics.empty())
      messaget(handler).warning() << diagnostics << messaget::eom;
    const auto tops = compilation->getRoot().topInstances;
    if(tops.size() != 1)
      refuse("cannot bind injected properties");
    top = tops.front();
  }
};

// Lower monitor state as a module of its own: its ports are its only access
// to the frozen design. Move its signals into the instance, and return the
// declarations of the new ones.
std::map<std::string, std::string> lower_monitor(
  const std::string &source,
  bool strict,
  const std::string &instance,
  const std::set<std::string> &frozen,
  symbol_tablet &table,
  verilog_injectiont::monitort &monitor,
  message_handlert &handler)
{
  boundt bound{source, strict, handler};
  const auto audit = audit_clock_domains(*bound.compilation);
  if(!audit.single_clock() || audit.unresolved)
    refuse("conflicting injection clock");
  slang_scopest scopes;
  const cmdlinet cmd;
  std::optional<verilog_elaborationt> typed;
  verilog_ebmc_languaget language{cmd, handler};
  language.elaboration = &typed;
  language.typed_frontend = [&](const cmdlinet &, message_handlert &)
  {
    verilog_elaborationt result;
    result.top_module = std::string(bound.top->name);
    result.top_standard = result.transition_standard =
      verilog_standardt::SV2023;
    result.module_standard.emplace(result.top_module, result.top_standard);
    result.symbol_table = loweringt::run(
      bound.driver,
      *bound.compilation,
      handler,
      strict,
      false,
      *bound.top,
      {},
      cmd,
      *bound.analysis,
      result,
      &scopes,
      audit,
      [] { return false; });
    return std::optional{std::move(result)};
  };
  auto model = language.transition_system();
  if(!model || !typed || scopes.size() != 1)
    refuse("cannot lower injected monitor");
  auto &system = *model;
  const auto &scope = scopes.begin()->second;
  if(!scope.nonconstant_initializers.empty())
    refuse("nonconstant initializer in injected state");

  const auto from =
    id2string(verilog_instance_ordert{*typed}.instances.front().first) + ".";
  const auto renamed = [&](const irep_idt &id)
  {
    const auto &name = id2string(id);
    return name.starts_with(from)
             ? irep_idt{instance + "." + name.substr(from.size())}
             : id;
  };
  const auto rename = [&](exprt &expr)
  {
    expr.visit_pre(
      [&](exprt &e)
      {
        if(e.id() == ID_symbol || e.id() == ID_next_symbol)
          e.set(ID_identifier, renamed(e.get(ID_identifier)));
      });
  };
  const auto move = [&](symbolt symbol)
  {
    symbol.name = renamed(symbol.name);
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    rename(symbol.value);
    return symbol;
  };
  for(const auto &[id, symbol] : system.symbol_table.symbols)
  {
    const auto &name = id2string(id);
    if(!name.starts_with(from))
      continue;
    // A port must name a frozen signal, and nothing else may.
    const bool port = frozen.contains(name.substr(from.size()));
    if(table.has_symbol(renamed(id)) != port)
      refuse("injected signal already declared: " + name.substr(from.size()));
    if(port)
      continue;
    monitor.symbols.push_back(move(symbol));
    if(const auto *declared = typed->symbol_table.lookup(id))
      table.insert(move(*declared));
  }
  const auto add =
    [&](const exprt &part, exprt::operandst &conjuncts)
  {
    std::vector<exprt> stack{part};
    while(!stack.empty())
    {
      auto expr = std::move(stack.back());
      stack.pop_back();
      if(expr.id() == ID_and)
        stack.insert(
          stack.end(), expr.operands().rbegin(), expr.operands().rend());
      else if(expr != true)
      {
        rename(expr);
        conjuncts.push_back(std::move(expr));
      }
    }
  };
  add(system.trans_expr.invar(), monitor.invar);
  add(system.trans_expr.init(), monitor.init);
  add(system.trans_expr.trans(), monitor.trans);
  return scope.declarations;
}

// The proxy has no module default. Restore it from the frozen
// module, which is sound only for a flat, call-free state predicate. Check
// the bound shape before property-local recovery can skip an unsafe item.
void check_proxy(const InstanceSymbol &proxy, const slang_scopet &scope)
{
  for(const auto &p : proxy.body.membersOfType<ProceduralBlockSymbol>())
  {
    const auto *a = module_assertion(p);
    const auto *clock =
      a ? a->propertySpec.as_if<ClockingAssertionExpr>() : nullptr;
    if(!clock)
      refuse("expected a single posedge signal");
    const auto *disable = clock->expr.as_if<DisableIffAssertionExpr>();
    const auto &body = disable ? disable->expr : clock->expr;
    if(
      scope.disabled && (a->assertionKind == AssertionKind::CoverProperty ||
                         !state_predicate(body)))
      refuse("unsupported inherited disable iff");
    // Reject writes, including output arguments, before local recovery.
    auto effects = makeVisitor(
      [&](auto &, const Expression &e)
      {
        if(has_effect(e, false))
          refuse("side effect in injected property");
      });
    clock->expr.visit(effects);
  }
}
} // namespace

std::pair<std::string, std::set<std::string>>
slang_to_ebmc::injected_reads(const std::string &text)
{
  itemt item{text};
  item.names.merge(item.reads);
  for(const auto &local : item.locals)
    item.names.erase(local);
  return {std::move(item.label), std::move(item.names)};
}

// Capture the declared types before storage lowering erases the distinction
// between logic and bit. No source files or compiler objects survive open.
void loweringt::snapshot(const InstanceSymbol &instance)
{
  auto &s = (*scopes)[current.names.module];
  s.invalid_default = !assertions.invalid_defaults.empty();
  s.disabled = ctx.compilation.getDefaultDisable(instance.body) != nullptr;
  const auto it = ctx.design.process_clocks.find(current.names.module);
  const auto domain = it == ctx.design.process_clocks.end()
                        ? indexed_designt::clock_domaint{}
                        : it->second;
  s.mixed = domain.mixed || ctx.design.gates.clocks.contains(domain.signal) ||
            (domain.signal && current.clock && domain.signal != current.clock);
  if(auto *clock = current.clock ? current.clock : domain.signal)
  {
    s.clock = clock->name;
    // Check the hierarchy once per input origin, not once per instance.
    const auto origin = ctx.design.input_origins.find(clock);
    if(origin != ctx.design.input_origins.end())
    {
      auto [it, fresh] = shared_origins.try_emplace(origin->second);
      if(fresh)
        it->second = sva.shared_clock(clock);
      s.shared_clock = it->second;
    }
    s.mixed |= instance.body.find(clock->name) != clock;
  }
  for(const auto &member : instance.body.members())
  {
    // Even members with no RTL symbol (e.g. an empty clocking block)
    // occupy a name in the scope where the label would be declared.
    if(member.name.empty())
      continue;
    auto &declaration = s.declarations[std::string(member.name)];
    if(
      member.kind == SymbolKind::Variable || member.kind == SymbolKind::Net ||
      member.kind == SymbolKind::Parameter)
    {
      const auto &type = member.as<ValueSymbol>().getType().getCanonicalType();
      // A gated clock has the value of its enable in the model.
      if(
        !type.isSimpleBitVector() || !ctx.identifiers.count(&member) ||
        ctx.design.gates.clocks.contains(&member))
        continue;
      if(auto level = ctx.scratch.resets.reset_levels.find(&member);
         level != ctx.scratch.resets.reset_levels.end())
      {
        s.reset_levels.emplace(member.name, level->second);
        s.reset_ports.emplace(member.name, ctx.scratch.resets.reset_ports.at(&member));
      }
      auto decl = type.toString() + " " + std::string(member.name);
      if(auto *param = member.as_if<ParameterSymbol>())
        decl = "localparam " + decl + " = " +
               param->getValue().integer().toString(LiteralBase::Binary);
      else if(auto *var = member.as_if<VariableSymbol>();
              var && var->getInitializer())
      {
        // Freeze the value, not the initializer's source dependencies. A
        // nonconstant initializer matters only if history can be cold.
        EvalContext eval(instance.body);
        auto value = var->getInitializer()->eval(eval);
        if(
          var->lifetime == VariableLifetime::Static && value.isInteger() &&
          eval.getAllDiagnostics().empty())
          decl += " = " + value.integer().toString(LiteralBase::Binary, true);
        else
          s.nonconstant_initializers.emplace(member.name);
      }
      declaration = decl + ";\n";
    }
  }
}

std::vector<verilog_assert_assume_cover_module_itemt> loweringt::inject(
  const InstanceSymbol &proxy,
  declaration_scratcht &builder,
  const irep_idt &instance,
  const irep_idt &module,
  bool flat,
  symbol_tablet &table,
  std::vector<irep_idt> &ids)
{
  // Populate the same written delay bounds used by assertion_expr. The
  // proxy has no RTL processes, ports or named assertion declarations.
  index_blocks(builder.local);
  builder.proxy = true;
  select_module(proxy);
  current.names.module = module;
  current.names.prefix = id2string(instance) + ".";
  current.names.top = flat;
  if(flat)
    sva.flat_scope = &proxy.body;
  ctx.symbols = std::move(table);
  for(const auto &var : proxy.body.members())
  {
    if(var.kind != SymbolKind::Parameter && var.kind != SymbolKind::Variable)
      continue;
    const auto name = current.names.prefix + std::string(var.name);
    if(!ctx.symbols.lookup(name))
      refuse("missing frozen signal " + name);
    ctx.identifiers.emplace(&var, name);
  }
  for(const auto &p : proxy.body.membersOfType<ProceduralBlockSymbol>())
  {
    rtl.process(p);
    const auto *block = p.getBody().as_if<BlockStatement>();
    if(!block || !block->blockSymbol)
      refuse("missing injected property label");
    ids.emplace_back(
      current.names.prefix + std::string(block->blockSymbol->name));
  }
  for(const auto &g : ctx.recovery.property_gaps)
    message.warning() << "slang frontend: unsupported " << g.construct
                      << messaget::eom;
  table = std::move(ctx.symbols);
  std::vector<verilog_assert_assume_cover_module_itemt> checked;
  for(auto &item : current.items.module_items())
    checked.push_back(to_verilog_assert_assume_cover_module_item(item));
  return checked;
}

verilog_injectiont slang_frontendt::inject(
  const verilog_elaborationt &design,
  const verilog_instance_ordert &order,
  const std::vector<verilog_injected_itemt> &items,
  const typed_frontend_sessiont *session,
  message_handlert &handler)
try
{
  std::vector<itemt> parsed;
  for(const auto &item : items)
    parsed.emplace_back(item.text);
  // Only SystemVerilog opens that retained a slang snapshot have the
  // declarations and clock facts needed to bind against the frozen design.
  if(design.transition_standard < verilog_standardt::SV2005)
    refuse("property injection requires SystemVerilog");
  if(!session)
    refuse("design required whole-design native fallback");
  const auto &[strict, scopes, hierarchical] =
    dynamic_cast<const slang_sessiont &>(*session);
  const bool flat = !hierarchical && order.instances.size() == 1;
  symbol_tablet table = design.symbol_table;
  verilog_injectiont result;
  std::vector<bool> found(items.size());
  for(size_t i = 0; i < order.instances.size(); ++i)
  {
    const auto &[instance, module] = order.instances[i];
    const auto snapshot = scopes.find(module);
    if(snapshot == scopes.end())
      refuse("missing frozen instance scope");
    const auto &scope = snapshot->second;
    std::string_view clock = scope.clock;
    std::set<std::string> names, reads, locals;
    std::string text, state;
    for(size_t j = 0; j < items.size(); ++j)
    {
      if(table.lookup_ref(module).base_name != items[j].module)
        continue;
      found[j] = true;
      const auto &item = parsed[j];
      // Labels must be fresh even against members without an RTL symbol.
      // Reject mixed domains and cross-instance disables before lowering.
      if(scope.declarations.count(item.label))
        refuse("injected property label already declared: " + item.label);
      if(clock.empty())
        clock = item.clock;
      if(scope.mixed || item.clock != clock)
        refuse("conflicting injection clock");
      // An invalid default needs an explicit override. Even an override
      // cannot mix a frozen default with calls or distinct instance clocks.
      if(
        (scope.invalid_default && !item.disable) ||
        (scope.disabled && (!flat || item.call)))
        refuse("unsupported inherited disable iff");
      if(!flat && item.disable && !scope.shared_clock)
        refuse("disable iff across instance clocks");
      // State steps with the model only on the one clock of the design.
      if(!item.state.empty() && !scope.shared_clock)
        refuse("conflicting injection clock");
      for(const auto &local : item.locals)
        if(scope.declarations.count(local) || !locals.insert(local).second)
          refuse("injected signal already declared: " + local);
      names.insert(item.names.begin(), item.names.end());
      reads.insert(item.reads.begin(), item.reads.end());
      state += item.state;
      text += item.source + "\n";
      result.owners.push_back(i);
    }
    if(text.empty())
      continue;

    // The declaration of a frozen signal, as a variable of that name
    const auto frozen = [&](const std::string &name) -> std::string
    {
      if(auto dot = name.rfind('.'); dot != std::string::npos)
      {
        const auto child = id2string(instance) + "." + name.substr(0, dot);
        const auto signal = name.substr(dot + 1);
        const auto owner = order.owner(child + "." + signal);
        if(
          owner >= order.instances.size() ||
          order.instances[owner].first != child)
          refuse("unknown child " + child);
        const auto &members =
          scopes.at(order.instances[owner].second).declarations;
        const auto decl = members.find(signal);
        const auto suffix = " " + signal + ";\n";
        if(decl == members.end() || !decl->second.ends_with(suffix))
          refuse("expected a plain child signal " + name);
        return decl->second.substr(0, decl->second.size() - suffix.size()) +
               " \\" + name + " ;\n";
      }
      auto decl = scope.declarations.find(name);
      if(decl == scope.declarations.end() || decl->second.empty())
        refuse("unsupported or unknown signal " + name);
      return decl->second;
    };
    std::map<std::string, std::string> local;
    if(!state.empty())
    {
      std::string ports, constants;
      for(const auto &name : locals)
        reads.erase(name);
      for(const auto &name : reads)
        if(auto decl = frozen(name); decl.starts_with("localparam "))
          constants += decl;
        else
          ports += (ports.empty() ? "input var " : ", input var ") +
                   decl.substr(0, std::min(decl.find(" = "), decl.size() - 2));
      local = lower_monitor(
        "module __monitor(" + ports + ");\n" + constants + state +
          "endmodule\n",
        strict,
        id2string(instance),
        reads,
        table,
        result.monitor,
        handler);
    }

    // Bind just the new items in a request-local compilation. Lower the
    // references to the actual frozen symbols, including parameter values.
    std::string source = "module __inject;\n";
    for(const auto &name : names)
    {
      const auto decl = local.find(name);
      if(locals.contains(name) && (decl == local.end() || decl->second.empty()))
        refuse("unsupported or unknown signal " + name);
      source += locals.contains(name) ? decl->second : frozen(name);
    }
    const boundt bound{source + text + "endmodule\n", strict, handler};
    std::vector<irep_idt> ids;
    check_proxy(*bound.top, scope);
    declaration_scratcht builder;
    auto &index = builder.local;
    // The proxy has no ports. Restore only a clock proved common to the
    // whole hierarchy when the original design was open.
    if(!flat && scope.shared_clock)
    {
      auto *signal = bound.top->body.find(clock);
      index.input_origins.emplace(signal, signal);
    }
    for(const auto &var : bound.top->body.membersOfType<VariableSymbol>())
    {
      if(scope.nonconstant_initializers.contains(var.name))
        index.unavailable_defaults.insert(&var);
      const std::string name(var.name);
      if(auto level = scope.reset_levels.find(name);
         level != scope.reset_levels.end())
      {
        index.reset_levels.emplace(&var, level->second);
        index.reset_ports.emplace(&var, scope.reset_ports.at(name));
        index.steady_inputs.insert(&var);
      }
    }
    auto checked =
      loweringt{bound.driver, *bound.compilation, handler, strict, builder}
        .inject(*bound.top, builder, instance, module, flat, table, ids);
    if(scope.default_disable)
      for(auto &item : checked)
        if(item.condition().id() != ID_sva_disable_iff)
          item.condition() = binary_exprt{
            *scope.default_disable,
            ID_sva_disable_iff,
            item.condition(),
            verilog_sva_property_typet{}};
    // Appending may neither introduce auxiliary wires nor allocate fresh
    // nondeterministic choices in the existing transition relation.
    const auto root = verilog_root_module_identifier();
    auto rtl = verilog_rtl_appended_properties(
      table,
      root,
      table.lookup_ref(module),
      checked,
      design.transition_standard,
      handler);
    if(!verilog_transition_relation_appended_properties(
         table, root, design.transition_standard, rtl, handler))
      refuse("the item uses $ND");
    for(const auto &id : ids)
      result.properties.push_back(table.lookup_ref(id));
    if(result.properties.size() != result.owners.size())
      refuse("missing injected property");
  }
  if(std::find(found.begin(), found.end(), false) != found.end())
    refuse("injection module has no instance");
  return result;
}
catch(const lowering_gapt &e)
{
  refuse(e.construct);
}
catch(const verilog_rtl_appended_unsupportedt &e)
{
  refuse(e.reason);
}
