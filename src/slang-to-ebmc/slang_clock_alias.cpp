#include "slang_clock.h"

namespace slang_to_ebmc
{
namespace
{
bool scalar(const Type &type)
{
  return type.isIntegral() && type.getBitWidth() == 1;
}

const ValueSymbol *scalar_port(const PortSymbol &port)
{
  const auto *value =
    port.internalSymbol ? port.internalSymbol->as_if<ValueSymbol>() : nullptr;
  if(
    !value || !scalar(port.getType()) || !scalar(value->getType()) ||
    port.getType().isFourState() != value->getType().isFourState())
    return nullptr;
  const auto *internal = port.getInternalExpr();
  if(internal && scalar_clock_signal(internal) != value)
    return nullptr;
  return value;
}

} // namespace

const Scope *
driver_scope(const Scope &scope, const analysis::AnalysisManager &am)
{
  if(am.getAnalyzedScope(scope))
    return &scope;

  const auto &symbol = scope.asSymbol();
  if(const auto *body = symbol.as_if<InstanceBodySymbol>())
  {
    const auto *instance = body->parentInstance;
    if(const auto *canonical = instance->getCanonicalBody())
      return canonical;
    const auto *parent = instance->getParentScope();
    const auto *checked = parent ? driver_scope(*parent, am) : nullptr;
    if(!checked || checked == parent)
      return &scope;
    const auto *same = checked->find(instance->name);
    const auto *other = same ? same->as_if<InstanceSymbol>() : nullptr;
    return other ? driver_scope(other->body, am) : nullptr;
  }
  if(
    !symbol.as_if<GenerateBlockSymbol>() &&
    !symbol.as_if<GenerateBlockArraySymbol>())
    return &scope;

  const auto *parent = symbol.getParentScope();
  const auto *checked = parent ? driver_scope(*parent, am) : nullptr;
  if(!checked || checked == parent)
    return checked ? &scope : nullptr;

  if(const auto *block = symbol.as_if<GenerateBlockSymbol>())
  {
    if(const auto *index = block->getArrayIndex())
    {
      const auto *array = checked->asSymbol().as_if<GenerateBlockArraySymbol>();
      if(array)
        for(const auto *entry : array->entries)
          if(entry->getArrayIndex() && *entry->getArrayIndex() == *index)
            return entry;
      return nullptr;
    }
    const auto *same = checked->find(block->getExternalName());
    return same ? same->as_if<GenerateBlockSymbol>() : nullptr;
  }
  const auto &array = symbol.as<GenerateBlockArraySymbol>();
  const auto *same = checked->find(array.getExternalName());
  return same ? same->as_if<GenerateBlockArraySymbol>() : nullptr;
}

const Expression *port_expression(const PortConnection &connection)
{
  auto *expression = connection.getExpression();
  if(const auto *assign =
       expression ? expression->as_if<AssignmentExpression>() : nullptr;
     assign && assign->isLValueArg())
    expression = &assign->left();
  return expression;
}

const ValueSymbol *scalar_clock_signal(const Expression *expression)
{
  if(
    !expression ||
    (expression->kind != ExpressionKind::NamedValue &&
     expression->kind != ExpressionKind::HierarchicalValue) ||
    !scalar(*expression->type))
    return nullptr;
  const auto *symbol = expression->getSymbolReference();
  if(
    !symbol ||
    (symbol->kind != SymbolKind::Net && symbol->kind != SymbolKind::Variable))
    return nullptr;
  return &symbol->as<ValueSymbol>();
}

clock_linkst::clock_linkst(
  analysis::AnalysisManager &am,
  const InstanceSymbol &top)
  : am(am)
{
  auto link =
    [&](const ValueSymbol &to, const ValueSymbol &from, const Symbol &driver)
  {
    auto [it, unique] = clock_links.emplace(&to, clock_linkt{&from, &driver});
    if(!unique)
      it->second = {nullptr, nullptr};
  };

  for(const auto *port : top.body.getPortList())
    if(const auto *p = port->as_if<PortSymbol>();
       p && p->direction == ArgumentDirection::In)
      if(const auto *value = scalar_port(*p);
         value && !value->getType().isSigned())
        clock_inputs.insert(value);

  auto visit = [&](auto &&self, const Scope &body) -> void
  {
    for(const auto &member : body.members())
    {
      if(const auto *inst = member.as_if<InstanceSymbol>())
      {
        for(const auto *connection : inst->getPortConnections())
        {
          const auto *port = connection->port.as_if<PortSymbol>();
          const auto *formal = port ? scalar_port(*port) : nullptr;
          const auto *expr = port_expression(*connection);
          if(!formal || !expr)
            continue;
          const auto *actual =
            scalar_clock_signal(&expr->unwrapImplicitConversions());
          if(!actual)
          {
            if(port->direction == ArgumentDirection::In)
              clock_links.emplace(formal, clock_linkt{nullptr, &inst->body});
            continue;
          }
          if(port->direction == ArgumentDirection::In)
          {
            connections.emplace(expr, formal);
            link(*formal, *actual, inst->body);
          }
          else if(port->direction == ArgumentDirection::Out)
            link(*actual, *formal, *inst);
        }
        self(self, inst->body);
      }
      else if(const auto *block = member.as_if<GenerateBlockSymbol>())
      {
        if(!block->isUninstantiated)
          self(self, *block);
      }
      else if(const auto *array = member.as_if<GenerateBlockArraySymbol>())
      {
        for(const auto *entry : array->entries)
          if(!entry->isUninstantiated)
            self(self, *entry);
      }
      else if(const auto *assign = member.as_if<ContinuousAssignSymbol>())
      {
        const auto *a = assign->getAssignment().as_if<AssignmentExpression>();
        if(!a || a->timingControl || assign->getDelay())
          continue;
        const auto strengths = assign->getDriveStrength();
        if(strengths.first || strengths.second)
          continue;
        const auto *target = scalar_clock_signal(&a->left());
        const auto *source =
          scalar_clock_signal(&a->right().unwrapImplicitConversions());
        if(target && source)
        {
          connections.emplace(&a->right(), target);
          link(*target, *source, *assign);
        }
      }
    }
  };
  visit(visit, top.body);
}

// Slang shares driver analysis across instances with identical bodies.
// Read drivers in that body, but always follow this instance's connections.
const ValueSymbol *clock_linkst::analyzed_value(const ValueSymbol &value) const
{
  const auto *parent = value.getParentScope();
  const auto *canonical = parent ? driver_scope(*parent, am) : nullptr;
  if(canonical == parent)
    return &value;
  const auto *same = canonical ? canonical->find(value.name) : nullptr;
  return same ? same->as_if<ValueSymbol>() : nullptr;
}

bool clock_passt::owns_reset_target(
  const ValueSymbol &value,
  const ProceduralBlockSymbol &process,
  uint64_t lo,
  uint64_t hi) const
{
  const auto *canonical = analyzed_value(value);
  if(!canonical || !process.getParentScope())
    return false;
  const auto *owner = driver_scope(*process.getParentScope(), am);
  bool exact = false;
  for(const auto *driver : am.getDrivers(*canonical))
  {
    const auto [first, last] = driver->getBounds();
    if(hi < first || last < lo)
      continue;
    const auto &writer = *driver->containingSymbol;
    if(
      &writer != &process &&
      (canonical == &value || !owner || writer.getParentScope() != owner ||
       !process.getSyntax() || writer.getSyntax() != process.getSyntax()))
      return false;
    exact |= driver->path.isFullyStatic() && first == lo && last == hi;
  }
  return exact;
}

const ValueSymbol *clock_passt::clock_source(
  const ValueSymbol &signal,
  SourceLocation diagnose) const
{
  const auto reject =
    [&](const ValueSymbol &at, const char *reason) -> const ValueSymbol *
  {
    if(diagnose)
      ctx.gap(diagnose, std::string(reason) + " " + at.getHierarchicalPath());
    return nullptr;
  };

  std::set<const ValueSymbol *> seen;
  for(auto *value = &signal;;)
  {
    if(!seen.insert(value).second)
      return reject(*value, "cycle in clock connections at");
    if(clock_gate && !clock_gate_enable(name(*value)).empty())
      return value;

    const bool primary = clock_inputs.count(value);
    const auto found = clock_links.find(value);
    if(const auto *init = wire_initializer(*value))
    {
      if(const auto *source =
           scalar_clock_signal(&init->unwrapImplicitConversions());
         source && !primary && found == clock_links.end())
      {
        if(
          ctx.semantics.multi_clock &&
          value->getType().isFourState() != source->getType().isFourState())
          ctx.gap(value->location, "clock alias changes value domain");
        value = source;
        continue;
      }
    }
    if(!primary && found == clock_links.end() && !diagnose)
      return nullptr;
    const auto drivers = am.getDrivers(*value);
    if(
      found != clock_links.end() && !found->second.source &&
      found->second.driver)
      return reject(
        *value, "derived input clock (check --clock-gate-contract)");
    if(
      drivers.size() > 1 ||
      (found != clock_links.end() && !found->second.source))
      return reject(*value, "multiple drivers for clock signal");
    if(!primary && found == clock_links.end())
    {
      if(master)
        ctx.timing_gap(diagnose, "multiple clock domains");
      return reject(
        *value, "unsupported clock source (check --clock-gate-contract)");
    }
    const bool changes_domain =
      !primary && value->getType().isFourState() !=
                    found->second.source->getType().isFourState();
    if(ctx.semantics.multi_clock && changes_domain)
      ctx.gap(value->location, "clock alias changes value domain");
    if(value->getInitializer() || changes_domain)
      return reject(*value, "unsupported clock source");

    // Connections belong to the actual instance. Slang may analyze its
    // identical canonical body instead, so check that body for extra drivers.
    const auto *canonical = analyzed_value(*value);
    if(!canonical)
      return reject(*value, "unsupported clock source");
    const auto checked = am.getDrivers(*canonical);
    if(checked.size() > 1)
      return reject(*value, "multiple drivers for clock signal");
    const auto *expected = primary ? nullptr : found->second.driver;
    auto matches = [&](const analysis::ValueDriver &driver)
    {
      if(primary || expected->kind == SymbolKind::InstanceBody)
        return driver.isInputPort();
      if(expected->kind == SymbolKind::Instance)
        return driver.flags.has(analysis::DriverFlags::OutputPort) &&
               driver.containingSymbol->location == expected->location;
      return driver.containingSymbol == expected ||
             (driver.containingSymbol->kind == SymbolKind::ContinuousAssign &&
              driver.containingSymbol->location == expected->location);
    };
    if(
      checked.size() != 1 || !matches(*checked.front()) ||
      (!drivers.empty() && !matches(*drivers.front())))
      return reject(*value, "unsupported clock source");
    if(primary)
      return value;
    value = found->second.source;
  }
}

const Expression *clock_passt::wire_initializer(
  const ValueSymbol &value,
  const analysis::AnalysisManager &am)
{
  const auto *net = value.as_if<NetSymbol>();
  if(!net || !net->getInitializer())
    return nullptr;
  // Slang can leave the driver list empty until a second driver appears.
  for(const auto *driver : am.getDrivers(*net))
    if(!driver->flags.has(analysis::DriverFlags::Initializer))
      return nullptr;
  return net->getInitializer();
}

bool clock_passt::data_use(const Expression &expr) const
{
  const auto enable = gated_clock_enable(expr);
  if(enable.empty())
    return false;
  // A direct wire or input port may carry a gated clock to another edge
  // only when driver analysis proves the same source at the far end.
  const auto binding = connections.find(&expr);
  const auto *source =
    binding == connections.end() ? nullptr : clock_source(*binding->second);
  return !source || clock_gate_enable(name(*source)) != enable;
}

// Only collapse a proven pass-through. Keep gates and inversions intact
// for the input-cone check after all RTL drivers have been collected.
const ValueSymbol *clock_passt::event_source(const Expression &level) const
{
  const auto *signal = scalar_clock_signal(&level);
  if(!signal)
    return nullptr;
  const auto *source = clock_source(*signal);
  if(source && !ctx.design.top_inputs.count(source))
    ctx.timing_gap(level.sourceRange.start(), "driven clock input");
  return source;
}

const Symbol *clock_passt::canonical(const Symbol *symbol) const
{
  if(!symbol)
    return nullptr;
  auto *signal = symbol->as_if<ValueSymbol>();
  const auto *source =
    signal ? clock_source(*signal, symbol->location) : nullptr;
  if(!source)
    ctx.timing_gap(symbol->location, "unsupported clock source");
  if(clock_gate && !clock_gate_enable(name(*source)).empty())
    return master;
  if(master && source != master)
    ctx.timing_gap(symbol->location, "multiple clock domains");
  return source;
}

void clock_passt::check_domains() const
{
  const Symbol *root = master;
  const auto check = [&](const Symbol *signal)
  {
    if(!signal)
      return;
    if(root && signal != root)
      ctx.timing_gap(signal->location, "multiple clock domains");
    root = signal;
  };
  for(const auto &[module, domain] : ctx.design.process_clocks)
  {
    if(domain.mixed)
      ctx.timing_gap(
        domain.signal ? domain.signal->location : SourceLocation{},
        "multiple clock domains");
    check(domain.signal);
  }
  for(const auto *signal : ctx.design.assertion_clocks)
    check(signal);
}
} // namespace slang_to_ebmc
