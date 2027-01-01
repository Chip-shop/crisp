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
} // namespace

// Edges go from a signal to every item that can drive it and from an
// item to every signal it mentions. Keeping a whole process preserves
// guards, array indices, partial assignments and co-writes.
void slang_dependenciest::build(const InstanceSymbol &top)
{
  const auto writes = [&](const Symbol &item, const Expression &lhs)
  {
    EvalContext eval{item};
    ValuePath::visitPaths(
      lhs,
      eval,
      [&](const ValuePath &path)
      {
        const auto *target = path.rootSymbol();
        if(target && signal(*target))
        {
          if(
            item.kind == SymbolKind::Subroutine ||
            (item.kind != SymbolKind::Port && owner(*target) != owner(item)))
            supported = false;
          dependencies[target].push_back(&item);
        }
      },
      true);
  };
  const auto index_item = [&](const Symbol &item, const auto &node)
  {
    bool control = false;
    const auto reference = [&](const Symbol &s)
    {
      if(signal(s) || s.kind == SymbolKind::Subroutine)
      {
        dependencies[&item].push_back(&s);
        if(control)
          controls[&item].push_back(&s);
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
        if(call.hasOutputArgs())
        {
          // Slang binds the memory as an assignment. The normal assignment
          // visitor records its driver, and reaching the memory keeps it.
          const auto args = call.arguments();
          const auto *out =
            args.size() > 1 ? args[1]->as_if<AssignmentExpression>() : nullptr;
          const auto name = call.getSubroutineName();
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
        if(
          index.steady_inputs.contains(reset_test(a.condition, true)) ||
          index.steady_inputs.contains(reset_test(a.condition, false)))
          guarded.insert(&item);
        const auto outer = control;
        control = true;
        a.condition.visit(v);
        control = outer;
        a.expr.visit(v);
      },
      [&](auto &v, const SignalEventControl &event)
      {
        const auto outer = control;
        control = true;
        v.visitDefault(event);
        control = outer;
      },
      [&](auto &v, const ImmediateAssertionStatement &a)
      {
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
    const auto path = id2string(verilog_root_module_identifier()) + "." +
                      instance.getHierarchicalPath();
    for(const auto *p : instance.body.getPortList())
    {
      const auto *port = p->as_if<PortSymbol>();
      if(
        !port || !port->internalSymbol || port->getInternalExpr() ||
        (port->direction != ArgumentDirection::In &&
         port->direction != ArgumentDirection::Out))
      {
        supported = false;
        break;
      }
      index.index_port(instance, *port, path + "." + std::string(port->name));
      if(port->direction == ArgumentDirection::In)
        inputs.push_back(port);
      if(instance.isTopLevel())
        continue;
      const auto *binding = instance.getPortConnection(*port);
      const auto *actual = binding ? port_expression(*binding) : nullptr;
      if(port->direction == ArgumentDirection::In)
        dependencies[port->internalSymbol].push_back(port);
      else if(actual)
      {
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
        if(!instance->isModule())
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
          properties.emplace(name, p);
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
        signals.emplace(prefix + std::string(s.name), &s);
        if(const auto *init = s.as<ValueSymbol>().getInitializer())
          index_item(s, *init);
      }
      else if(const auto *sub = s.as_if<SubroutineSymbol>())
      {
        if(index.live_calls.contains(sub))
          index_item(s, sub->getBody());
      }
      else if(
        s.kind == SymbolKind::CheckerInstance ||
        s.kind == SymbolKind::PrimitiveInstance ||
        s.kind == SymbolKind::NetAlias || s.kind == SymbolKind::DefParam ||
        s.kind == SymbolKind::ClockingBlock)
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
  // No query needs the write set of the full design after index_port.
  index.driven.clear();
}

std::optional<slang_conet>
slang_dependenciest::select(const typed_frontend_queryt &query) const
{
  if(query.full || !supported || query.properties.empty())
    return {};
  slang_conet cone{index, instances.size() == 1};
  std::vector<const Symbol *> work, boundary;
  std::unordered_set<const Symbol *> cuts;
  const std::string prefix = std::string(instances.front()->name) + ".";
  for(const auto &pattern : query.cuts)
  {
    if(pattern.find_first_of("*?") != std::string::npos)
      return {};
    const auto it =
      signals.find(pattern.starts_with(prefix) ? pattern : prefix + pattern);
    if(it == signals.end() || index.reset_levels.contains(it->second))
      return {}; // Preserve every reset-mask diagnostic from the full design.
    cuts.insert(it->second);
    work.push_back(it->second);
  }
  for(const auto &id : query.required)
  {
    const auto it = signals.find(id2string(strip_verilog_root_prefix(id)));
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
          auto it = signals.find(path + name);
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
  for(const auto &name : query.properties)
  {
    const auto it = properties.find(name);
    if(it == properties.end())
    {
      if(!injected.contains(name))
        return {};
      continue;
    }
    const auto *p = it->second;
    if(query.predicate_only || (query.defer_assumptions && guarded.contains(p)))
    {
      // An input guard can discharge the check independently of data.
      // Close the clock and disable cones before testing containment.
      cone.live.insert(p);
      add(boundary, dependencies, p);
      add(work, controls, p);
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
  if(query.defer_assumptions)
    for(auto *s : boundary)
      if(signal(*s))
        cone.boundary.insert(s);
  for(const auto *a : assumptions)
  {
    if(query.defer_assumptions)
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
  for(const auto &name : query.properties)
    if(const auto it = properties.find(name); it != properties.end())
      add(work, controls, it->second);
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

  std::unordered_set<const InstanceSymbol *> ancestors;
  const auto include = [&](const Symbol *item)
  {
    for(auto *i = owner(*item); i && ancestors.insert(i).second; i = owner(*i))
      if(i->isTopLevel())
        break;
  };
  for(const auto *item : cone.live)
    include(item);
  for(const auto *item : cone.boundary)
    include(item);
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
