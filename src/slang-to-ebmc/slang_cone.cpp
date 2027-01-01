#include "slang_clock.h"
#include "slang_lowering.h"

#include <slang/ast/EvalContext.h>
#include <slang/ast/ValuePath.h>

#include <algorithm>

namespace slang_to_ebmc
{
namespace
{
bool signal(const Symbol &s)
{
  if(s.kind != SymbolKind::Net && s.kind != SymbolKind::Variable)
    return false;
  const auto scope = s.getParentScope()->asSymbol().kind;
  return scope == SymbolKind::InstanceBody ||
         scope == SymbolKind::GenerateBlock;
}

const InstanceSymbol *owner(const Symbol &s)
{
  const auto *body = s.getParentScope()->getContainingInstance();
  return body ? body->parentInstance : nullptr;
}

// Lowering uses Slang paths for instances and the symbol's base name for
// the final component. Accept Slang's escaped spelling of the leaf too.
auto find_path(const auto &symbols, const std::string &path)
{
  const auto exact = symbols.find(path);
  if(exact != symbols.end())
    return exact;
  const auto start = path.rfind(".\\");
  if(start == std::string::npos)
    return exact;
  const auto end = path.find(' ', start);
  if(end != std::string::npos && end + 1 != path.size())
    return exact; // the escape belongs to an enclosing instance
  return symbols.find(
    path.substr(0, start + 1) + path.substr(start + 2, end - start - 2));
}
} // namespace

// Edges go from a signal to every item that can drive it and from an
// item to every signal it mentions. Keeping a whole process preserves
// guards, array indices, partial assignments and co-writes.
void slang_dependenciest::build(const InstanceSymbol &top)
{
  std::vector<std::pair<const Symbol *, const Symbol *>> guards;
  // An alias or inout binding can drive either end. Keep the containing
  // instance opaque and count each endpoint as a possible write, including
  // for the input-port coercion check below. Only local net names and
  // constant slices have a known endpoint in this scope.
  const auto endpoint = [&](const Symbol &item,
                            const Expression &ref,
                            const InstanceSymbol *scope)
  {
    const Expression *base = &ref;
    if(const auto *bit = ref.as_if<ElementSelectExpression>())
      base = &bit->value();
    else if(const auto *part = ref.as_if<RangeSelectExpression>())
      base = &part->value();
    const auto *name = base->as_if<NamedValueExpression>();
    EvalContext eval{item};
    if(
      !scope || !name || name->symbol.kind != SymbolKind::Net ||
      !signal(name->symbol) || owner(name->symbol) != scope ||
      (base != &ref && !ValuePath(ref, eval).isFullyStatic()))
    {
      supported = false;
      return;
    }
    opaque.insert(&name->symbol);
    dependencies[&name->symbol].push_back(&item);
  };
  const auto writes = [&](const Symbol &item, const Expression &lhs)
  {
    EvalContext eval{item};
    ValuePath::visitPaths(
      lhs,
      eval,
      [&](const ValuePath &path)
      {
        const auto *target = path.rootSymbol();
        if(target && target->kind == SymbolKind::ModportPort)
          supported = false; // the underlying write may cross an interface
        if(target && signal(*target))
        {
          const auto *scope = owner(*target);
          if(
            item.kind == SymbolKind::Subroutine ||
            (item.kind != SymbolKind::Port && scope != owner(item) &&
             (!scope || !scope->isInterface())))
            supported = false;
          // A predicate alone can require the extra wire of a UDP cast.
          if(item.kind == SymbolKind::PrimitiveInstance)
            opaque.insert(target);
          dependencies[target].push_back(&item);
        }
      },
      true);
  };
  const auto index_item = [&](const Symbol &item, const auto &node)
  {
    const auto *process = item.as_if<ProceduralBlockSymbol>();
    bool control = false, clock = false;
    const auto reference = [&](const Symbol &s)
    {
      if(s.kind == SymbolKind::ClockVar || s.kind == SymbolKind::ModportPort)
        opaque.insert(&item);
      if(signal(s) || s.kind == SymbolKind::Subroutine)
      {
        dependencies[&item].push_back(&s);
        if(control)
          controls[&item].push_back(&s);
        if(clock && process && process->isFromAssertion)
          sampling[&item].push_back(&s);
      }
    };
    auto visitor = makeVisitor(
      [&](auto &, const NamedValueExpression &e) { reference(e.symbol); },
      [&](auto &, const HierarchicalValueExpression &e)
      { reference(e.symbol); },
      [&](auto &v, const AssignmentExpression &a)
      {
        writes(item, a.left());
        v.visitDefault(a);
      },
      [&](auto &v, const UnaryExpression &u)
      {
        if(OpInfo::isLValue(u.op))
          writes(item, u.operand());
        v.visitDefault(u);
      },
      [&](auto &v, const VariableDeclStatement &decl)
      {
        if(const auto *init = decl.symbol.getInitializer())
          init->visit(v);
      },
      [&](auto &, const ProceduralAssignStatement &) { supported = false; },
      [&](auto &, const ProceduralDeassignStatement &) { supported = false; },
      [&](auto &v, const AssertionInstanceExpression &use)
      {
        // Slang visits the bound body and local initializers at each use.
        // Keep the corresponding declaration for the Verilog symbol table.
        dependencies[&item].push_back(&use.symbol);
        v.visitDefault(use);
      },
      [&](auto &v, const CallExpression &call)
      {
        const auto name = call.getSubroutineName();
        if(call.isSystemCall() && (name == "$readmemh" || name == "$readmemb"))
          external_data = true;
        if(call.hasOutputArgs())
        {
          // Slang binds the memory as an assignment. The normal assignment
          // visitor records its driver, and reaching the memory keeps it.
          const auto args = call.arguments();
          const auto *out =
            args.size() > 1 ? args[1]->as_if<AssignmentExpression>() : nullptr;
          if(
            !call.isSystemCall() ||
            (name != "$readmemh" && name != "$readmemb") || !out ||
            !out->isLValueArg())
            supported = false;
        }
        if(call.thisClass())
          supported = false;
        else if(!call.isSystemCall())
          reference(*std::get<const SubroutineSymbol *>(call.subroutine));
        v.visitDefault(call);
      },
      [&](auto &v, const DisableIffAssertionExpr &a)
      {
        for(bool high : {false, true})
          if(const auto *s = reset_test(a.condition, high);
             s && index.steady_inputs.contains(s))
            guards.emplace_back(&item, s);
        const auto outer = control;
        control = true;
        a.condition.visit(v);
        control = outer;
        a.expr.visit(v);
      },
      [&](auto &v, const SignalEventControl &event)
      {
        if(clocking_reference(event))
          opaque.insert(&item);
        const auto outer = control;
        const auto outer_clock = clock;
        control = clock = true;
        v.visitDefault(event);
        clock = outer_clock;
        control = outer;
      },
      [&](auto &v, const ImmediateAssertionStatement &a)
      {
        procedural_checks.push_back(&item);
        // A diagnostic assertion need not pull an unrelated instance into
        // a named concurrent goal. Still index the whole enclosing process.
        const auto *action =
          a.ifFalse ? a.ifFalse->as_if<ExpressionStatement>() : nullptr;
        const auto *call =
          action ? action->expr.as_if<CallExpression>() : nullptr;
        if(
          item.kind != SymbolKind::ProceduralBlock ||
          a.assertionKind != AssertionKind::Assert ||
          has_effect(a.cond, false) ||
          (a.ifTrue && a.ifTrue->kind != StatementKind::Empty) ||
          (a.ifFalse &&
           (!call || !call->isSystemCall() ||
            !severity_task(call->getSubroutineName()))))
          supported = false;
        v.visitDefault(a);
      },
      [&](auto &v, const ConcurrentAssertionStatement &a)
      {
        if(
          item.kind != SymbolKind::ProceduralBlock ||
          !item.as<ProceduralBlockSymbol>().isFromAssertion || a.ifFalse ||
          (a.ifTrue && a.ifTrue->kind != StatementKind::Empty))
          supported = false;
        v.visitDefault(a);
      });
    node.visit(visitor);
  };

  std::vector<const PortSymbol *> inputs;
  const auto ports = [&](const InstanceSymbol &instance)
  {
    instances.push_back(&instance);
    if(instance.isInterface())
      opaque.insert(&instance);
    const auto path = id2string(verilog_root_module_identifier()) + "." +
                      instance.getHierarchicalPath();
    for(const auto *p : instance.body.getPortList())
    {
      if(p->kind == SymbolKind::InterfacePort)
      {
        opaque.insert(&instance);
        continue;
      }
      const auto *port = p->as_if<PortSymbol>();
      if(
        !port || !port->internalSymbol || port->getInternalExpr() ||
        port->direction == ArgumentDirection::Ref)
      {
        supported = false;
        break;
      }
      index.index_port(instance, *port, path + "." + std::string(port->name));
      if(port->direction == ArgumentDirection::In)
        inputs.push_back(port);
      else if(port->direction == ArgumentDirection::InOut)
        opaque.insert(&instance);
      if(instance.isTopLevel())
        continue;
      const auto *binding = instance.getPortConnection(*port);
      const auto *actual = binding ? port_expression(*binding) : nullptr;
      if(port->direction == ArgumentDirection::In)
        dependencies[port->internalSymbol].push_back(port);
      else if(actual)
      {
        if(port->direction == ArgumentDirection::InOut)
          endpoint(*port, *actual, owner(instance));
        else
          writes(*port, *actual);
        dependencies[port].push_back(port->internalSymbol);
      }
      if(actual)
        index_item(*port, *actual);
    }
    return path + "$module";
  };
  const auto visit = [&](auto &&self,
                         const Scope &scope,
                         const irep_idt &module) -> void
  {
    const auto prefix = scope.asSymbol().getHierarchicalPath() + ".";
    for(const auto &s : scope.members())
    {
      if(!supported)
        return;
      if(const auto *instance = s.as_if<InstanceSymbol>())
      {
        if(!instance->isModule() && !instance->isInterface())
        {
          supported = false;
          return;
        }
        self(self, instance->body, ports(*instance));
      }
      else if(const auto *array = s.as_if<InstanceArraySymbol>())
        self(self, *array, module);
      else if(const auto *loop = s.as_if<GenerateBlockArraySymbol>())
      {
        for(const auto *block : loop->entries)
          self(self, *block, module);
      }
      else if(const auto *block = s.as_if<GenerateBlockSymbol>())
      {
        if(!block->isUninstantiated)
          self(self, *block, module);
      }
      else if(const auto *p = s.as_if<ProceduralBlockSymbol>())
      {
        index.index_process(module, *p);
        if(p->isFromAssertion)
        {
          const auto *a = module_assertion(*p);
          const auto *block = p->getBody().as_if<BlockStatement>();
          if(!a || !block || !block->blockSymbol)
          {
            supported = false; // retain the original numbers of unnamed checks
            return;
          }
          const auto name = prefix + std::string(block->blockSymbol->name);
          if(!properties.emplace(name, p).second)
            supported = false;
          if(
            a->assertionKind == AssertionKind::Assume ||
            a->assertionKind == AssertionKind::Restrict)
            assumptions.push_back(p);
        }
        index_item(s, p->getBody());
      }
      else if(const auto *a = s.as_if<ContinuousAssignSymbol>())
        index_item(s, a->getAssignment());
      else if(signal(s))
      {
        if(!signals.emplace(prefix + std::string(s.name), &s).second)
          supported = false;
        if(const auto *init = s.as<ValueSymbol>().getInitializer())
          index_item(s, *init);
      }
      else if(const auto *sub = s.as_if<SubroutineSymbol>())
      {
        if(index.live_calls.contains(sub))
          index_item(s, sub->getBody());
      }
      else if(const auto *gate = s.as_if<PrimitiveInstanceSymbol>())
      {
        // Slang binds directional outputs as assignment expressions.
        // Switches instead bind their first two terminals as lvalues.
        opaque.insert(gate);
        const auto pins = gate->getPortConnections();
        for(std::size_t i = 0; i < pins.size(); ++i)
        {
          if(gate->primitiveType.primitiveKind == PrimitiveSymbol::BiDiSwitch &&
             i < 2)
            writes(s, *pins[i]);
          index_item(s, *pins[i]);
        }
      }
      else if(const auto *block = s.as_if<ClockingBlockSymbol>())
      {
        opaque.insert(owner(s));
        if(block->isGlobal)
          supported = false;
        for(const auto &member : block->members())
        {
          const auto *var = member.as_if<ClockVarSymbol>();
          if(!var || var->direction != ArgumentDirection::In ||
             !var->getInitializer() || has_effect(*var->getInitializer(), false))
            supported = false;
        }
      }
      else if(const auto *alias = s.as_if<NetAliasSymbol>())
      {
        const auto *host = owner(s);
        const auto refs = alias->getNetReferences();
        if(!host || host->isTopLevel() || refs.size() < 2)
          supported = false;
        else
        {
          opaque.insert(host);
          for(const auto *ref : refs)
            endpoint(s, *ref, host);
        }
      }
      else if(
        s.kind == SymbolKind::CheckerInstance || s.kind == SymbolKind::DefParam)
        supported = false;
    }
  };

  ports(top);
  visit(visit, top.body, verilog_module_symbol(std::string(top.name)));
  // An input driven inside the design can be coerced to inout. Check
  // actual write targets here. index.driven also contains subscript reads.
  for(const auto *p : inputs)
    if(
      auto it = dependencies.find(p->internalSymbol);
      it != dependencies.end() &&
      std::ranges::any_of(it->second, [p](auto *d) { return d != p; }))
      supported = false;
  // An assumption that shares only the sampling clock cannot constrain
  // the disable input. Match direct port aliases across monitor instances.
  const auto origin = [&](const Symbol *s)
  {
    const auto it = index.input_origins.find(s);
    return it == index.input_origins.end() ? s : it->second;
  };
  std::unordered_set<const Symbol *> mentioned;
  for(const auto *a : assumptions)
    if(auto it = dependencies.find(a); it != dependencies.end())
      for(const auto *s : it->second)
        if(signal(*s))
          mentioned.insert(origin(s));
  for(const auto &[property, guard] : guards)
    if(mentioned.contains(origin(guard)))
      guarded.insert(property);
  // No query needs the write set of the full design after index_port.
  index.driven.clear();
}

std::optional<slang_conet>
slang_dependenciest::select(const typed_frontend_queryt &query, bool listing) const
{
  const bool inventory = query.predicate_only && query.properties.empty();
  if(query.full || !supported || (query.properties.empty() && !inventory))
    return {};
  const bool defer = query.defer_assumptions && !inventory;
  slang_conet cone{index, instances.size() == 1};
  std::vector<const Symbol *> work, boundary;
  std::unordered_set<const Symbol *> cuts;
  const std::string prefix = std::string(instances.front()->name) + ".";
  for(const auto &pattern : query.cuts)
  {
    if(pattern.find_first_of("*?") != std::string::npos)
      return {};
    const auto it = find_path(
      signals, pattern.starts_with(prefix) ? pattern : prefix + pattern);
    if(it == signals.end() || index.reset_levels.contains(it->second))
      return {}; // Preserve every reset-mask diagnostic from the full design.
    cuts.insert(it->second);
    work.push_back(it->second);
  }
  for(const auto &id : query.required)
  {
    const auto it =
      find_path(signals, id2string(strip_verilog_root_prefix(id)));
    if(it == signals.end())
      return {};
    work.push_back(it->second);
  }
  std::set<std::string> injected;
  for(const auto &item : query.inject)
  {
    const auto [label, reads] = injected_reads(item.text);
    for(const auto *instance : instances)
      if(instance->getDefinition().name == id2string(item.module))
      {
        work.push_back(instance);
        const auto path = instance->getHierarchicalPath() + ".";
        injected.insert(path + label);
        for(const auto &name : reads)
        {
          auto it = find_path(signals, path + name);
          if(it == signals.end())
            return {};
          work.push_back(it->second);
        }
      }
  }
  const auto add = [](auto &dest, const auto &map, const Symbol *item)
  {
    if(auto it = map.find(item); it != map.end())
      dest.insert(dest.end(), it->second.begin(), it->second.end());
  };
  std::vector<const Symbol *> roots;
  if(inventory)
  {
    // Immediate checks may share a process with procedural assignments.
    // Keep the whole process including its data and control dependencies.
    work.insert(work.end(), procedural_checks.begin(), procedural_checks.end());
    // The assumption loop below retains every disable driver needed to
    // settle the original expressions for the composition ledger.
    for(const auto &[name, p] : properties)
    {
      const auto kind =
        module_assertion(p->as<ProceduralBlockSymbol>())->assertionKind;
      if(kind != AssertionKind::Assume && kind != AssertionKind::Restrict)
        roots.push_back(p);
    }
  }
  for(const auto &name : query.properties)
  {
    const auto it = find_path(properties, name);
    if(it == properties.end())
    {
      if(!injected.contains(name))
        return {};
      continue;
    }
    roots.push_back(it->second);
  }
  const bool try_guard =
    query.required.empty() && (defer || !query.cuts.empty());
  for(const auto *p : roots)
  {
    if(query.predicate_only || (try_guard && guarded.contains(p)))
    {
      // Only the unfiltered name inventory can leave assertion-only
      // disable operands open. A solve needs the settled post-edge value.
      cone.live.insert(p);
      add(boundary, dependencies, p);
      add(work, inventory && listing ? sampling : controls, p);
    }
    else
      work.push_back(p);
  }
  const auto close = [&]
  {
    while(!work.empty())
    {
      const auto *item = work.back();
      work.pop_back();
      if(cone.live.insert(item).second)
        add(cuts.contains(item) ? boundary : work, dependencies, item);
    }
  };
  close();
  if(defer)
    for(auto *s : boundary)
      if(signal(*s))
        cone.boundary.insert(s);
  for(const auto *a : assumptions)
  {
    if(cone.live.contains(a))
      continue; // Inventory includes every assumption as a predicate root.
    if(defer)
    {
      const auto outside = [&](auto *s)
      {
        return (signal(*s) || s->kind == SymbolKind::Subroutine) &&
               !cone.live.contains(s) && !cone.boundary.contains(s);
      };
      if(
        const auto it = dependencies.find(a);
        it != dependencies.end() && std::ranges::any_of(it->second, outside))
      {
        cone.deferred = true;
        continue;
      }
    }
    cone.live.insert(a);
    add(boundary, dependencies, a);
    add(work, controls, a);
  }
  // A disable condition can depend on post-edge register values. A cut
  // inside it is sensitive to whether settling precedes or follows cutting.
  if(!cuts.empty())
    for(const auto *p : roots)
      add(work, controls, p);
  if(!cuts.empty() && !work.empty())
  {
    std::unordered_set<const Symbol *> seen;
    auto pending = work;
    while(!pending.empty())
    {
      const auto *item = pending.back();
      pending.pop_back();
      if(cuts.contains(item))
        return {};
      if(seen.insert(item).second)
        add(pending, dependencies, item);
    }
  }
  close();

  // Retain the immediate cut drivers for apply_cutpoints, and the
  // assumption expressions for validation. Leave their RTL operands open.
  while(!boundary.empty())
  {
    const auto *item = boundary.back();
    boundary.pop_back();
    if(cone.live.contains(item))
      continue;
    if(signal(*item))
      cone.boundary.insert(item);
    else
    {
      // A retained cut driver may also assign a different variable. It
      // cannot be demoted to a free net while that assignment is present.
      if(const auto it = dependencies.find(item); it != dependencies.end())
        for(const auto *s : it->second)
          if(signal(*s) && !cuts.contains(s))
            if(
              auto d = dependencies.find(s);
              d != dependencies.end() &&
              std::ranges::find(d->second, item) != d->second.end())
              work.push_back(s);
      close();
      if(cone.live.contains(item))
        continue;
      cone.live.insert(item);
      add(boundary, dependencies, item);
    }
  }

  // Opaque instances still participate in port connectivity, hierarchy,
  // and property discovery. Reaching one requires the exact Slang model.
  std::unordered_set<const InstanceSymbol *> ancestors;
  const auto include = [&](const Symbol *item)
  {
    if(opaque.contains(item))
      return false;
    for(auto *i = owner(*item); i && ancestors.insert(i).second; i = owner(*i))
    {
      if(opaque.contains(i))
        return false;
      if(i->isTopLevel())
        break;
    }
    return true;
  };
  if(!std::ranges::all_of(cone.live, include) ||
     !std::ranges::all_of(cone.boundary, include))
    return {};
  cone.live.insert(ancestors.begin(), ancestors.end());
  return cone;
}

bool slang_conet::includes(const Symbol &item, bool declaration) const
{
  switch(item.kind)
  {
  case SymbolKind::Variable:
  case SymbolKind::Net:
    return live.contains(&item) || (declaration && boundary.contains(&item));
  case SymbolKind::Instance:
  case SymbolKind::PrimitiveInstance:
  case SymbolKind::Property:
  case SymbolKind::Sequence:
  case SymbolKind::Subroutine:
  case SymbolKind::ContinuousAssign:
  case SymbolKind::ProceduralBlock:
    return live.contains(&item);
  default:
    return true;
  }
}
} // namespace slang_to_ebmc
