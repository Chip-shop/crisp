// veval's lowering inside Crisp (spec 25): veval's lowerDesign, called as a
// library with the task's settings, writing one product per landing instance
// into the task's scratch directory.
// Built in ebmc.mk with the engine's flags.
#include "engine.hpp"
#include "vacuity.hpp"

#include <frontend/rtl/ElaboratedDesign.h>
#include <frontend/sva/LocalVariables.h>
#include <frontend/sva/Properties.h>
#include <lowering/LowerDesign.h>
#include <lowering/output/WriteLocalSpecs.h>

#include <ebmc/transition_system.h>
#include <util/namespace.h>
#include <verilog/verilog_bits.h>

#include <algorithm>
#include <map>
#include <set>
#include <stdexcept>

namespace crisp::check {

namespace fs = std::filesystem;
using namespace veval;

namespace {

// The one-bit signal whose value a reset contract fixes, if it has that form.
std::optional<front::Reset> reset_premise(const exprt& predicate) {
    const auto bit = [](const exprt& e) { return verilog_bits_opt(e.type()) == mp_integer{1}; };
    const exprt* e = &predicate;
    bool low = false;
    for (; e->operands().size() == 1 && bit(e->operands()[0]); e = &e->operands()[0]) {
        if (e->id() == ID_not || (e->id() == ID_bitnot && bit(*e))) low = !low;
        else if (e->id() != ID_typecast) return {};
    }
    if (e->id() != ID_symbol || !bit(*e)) return {};
    const auto name = id2string(to_symbol_expr(*e).get_identifier());
    return front::Reset{name.substr(name.rfind('.') + 1), low ? front::Polarity::low : front::Polarity::high};
}

} // namespace

std::vector<VevalLanding> lower_for_veval(const front::Task& task, const fs::path& scratch, Reporter reporter) {
    if (!task.top) throw std::runtime_error("veval needs [design] top");
    frontend::ElaborateOptions options;
    for (const auto& file : task.files) options.files.push_back(fs::absolute(file.value).string());
    options.top = task.top->value;
    // As the solver's command line (engine.cpp).
    const bool relaxed = task.rtl_mode.value == front::RtlMode::relaxed;
    options.frontend = task.frontend.value == front::Frontend::native ? "native" : relaxed ? "slang" : "slang-strict";
    options.allowConstantOobRead = relaxed && task.frontend.value == front::Frontend::native;
    for (const auto& dir : task.includes) options.includePaths.push_back(dir.value.string());
    for (const auto& define : task.defines)
        options.defines.push_back(define.value.name + (define.value.value ? "=" + *define.value.value : ""));
    auto design = frontend::ElaboratedDesign::elaborate(options);
    auto& system = design.transitionSystem();

    auto set = sva::readProperties(system, design.messageHandler());
    // properties PATTERN (spec 20) selects the assertions to lower; assumptions all stay.
    const auto selected = [&](const std::string& name) {
        if (task.properties.empty()) return true;
        for (const auto& pattern : task.properties)
            if (pattern_matches(pattern.value, name)) return true;
        return false;
    };
    set.properties.erase(std::remove_if(set.properties.begin(), set.properties.end(), [&](const auto& p) {
        return !p.isAssumption && !p.isResetContract && !selected(p.name);
    }), set.properties.end());

    // Announce the assertions in source order; those veval cannot state get a reason.
    std::size_t index = 0;
    for (const auto& property : set.properties)
        if (!property.isAssumption && !property.isResetContract) reporter.send(index++, "pending", property.name);
    for (const auto& item : set.unsupported) {
        if (item.isAssumption || item.isResetContract || !selected(item.property)) continue;
        reporter.send(index, "pending", item.property);
        reporter.send(index++, "unlowered", "veval cannot encode it: " + item.reason);
    }

    // veval normally prints the normalized formula, where |=> can already
    // be an OR and |-> a property-level "implies". Carry the elaborated
    // implication through the same port/slice substitutions into the product
    // so the local solver can identify its antecedent just as at the top.
    for (auto& property : set.properties) {
        if (property.isAssumption || property.isResetContract || sva::hasLocalVariables(property.sentence)) continue;
        if (auto sentence = local_implication(property.original)) property.sentence = std::move(*sentence);
    }

    const auto lowered = lowering::lowerDesign(design, set);
    const auto& edges = lowered.edges;

    // One clock may have several names: aliases, and a child's input port
    // connected straight to the parent's signal.
    std::map<std::string, std::string> same;
    const auto find = [&](std::string name) {
        for (;;) {
            const auto it = same.find(name);
            if (it == same.end() || it->second == name) return name;
            name = it->second;
        }
    };
    const auto strip = [](std::string name) { // Verilog::$root.top.clk -> top.clk
        for (const std::string prefix : {"Verilog::", "$root."})
            if (name.compare(0, prefix.size(), prefix) == 0) name.erase(0, prefix.size());
        return name;
    };
    const auto unite = [&](const std::string& a, const std::string& b) {
        const auto x = find(strip(a)), y = find(strip(b));
        if (x != y) same[x] = y;
    };
    for (const auto& [name, representative] : lowered.aliases) unite(id2string(name), id2string(representative));
    for (const auto& edge : edges)
        for (const auto& binding : edge.bindings)
            if (!binding.isOutput && binding.parentExpr.id() == ID_symbol)
                unite(id2string(binding.port.get_identifier()),
                      id2string(to_symbol_expr(binding.parentExpr).get_identifier()));
    const auto net = [&](const std::string& name) { return find(strip(name)); };
    std::set<std::string> clocks;
    for (const auto& [property, clock] : set.samplingClocks) clocks.insert(net(clock));
    if (clocks.size() > 1) {
        std::string list;
        for (const auto& clock : clocks) list += (list.empty() ? "" : ", ") + clock;
        throw std::runtime_error("veval: the properties are sampled on more than one clock (" + list +
                                 "); veval supports a single clock");
    }

    std::map<std::string, const lowering::InstanceEdge*> checked;
    for (const auto& landing : lowered.landings)
        if (!landing.isAssumption && !landing.isResetContract && landing.refusal.empty())
            checked.emplace(landing.edge->instance, landing.edge);
    // An assumption that cannot be stated at a checked instance is missing from
    // its check; the explanation must say so.
    std::map<std::pair<std::string, std::string>, std::string> refusals;
    for (const auto& landing : lowered.landings)
        refusals.emplace(std::pair(landing.property, landing.edge->instance), landing.refusal);
    std::set<std::string> assumptions;
    for (const auto& property : set.properties)
        if (property.isAssumption && !property.isResetContract) assumptions.insert(property.name);
    for (const auto& assumption : assumptions) {
        for (const auto& [instance, edge] : checked) {
            const auto found = refusals.find({assumption, instance});
            const auto reason = found == refusals.end() ? std::string("arrives blocked") : found->second;
            if (!reason.empty()) reporter.send(0, "missing", instance + '\t' + assumption + '\t' + reason);
        }
    }
    // [design] reset NAME (spec 25, 2.4.5): the input port of each checked
    // instance on the same net as the top's NAME gets the reset in its check.
    if (task.reset) {
        const auto reset = net(task.top->value + "." + task.reset->value.signal);
        for (const auto& [instance, edge] : checked) {
            for (const auto& binding : edge->bindings) {
                const auto port = strip(id2string(binding.port.get_identifier()));
                const auto prefix = instance + ".";
                if (binding.isOutput || port.compare(0, prefix.size(), prefix) != 0 || net(port) != reset) continue;
                reporter.send(0, "reset", instance + '\t' + port.substr(prefix.size()));
                break;
            }
        }
    }
    // A reset contract that gives a checked instance no initial-state premise
    // leaves its check without the reset.
    for (const auto& property : set.properties) {
        if (!property.isResetContract) continue;
        for (const auto& [instance, edge] : checked) {
            const auto found = lowered.premises.find(instance);
            const bool reset = found != lowered.premises.end() &&
                std::any_of(found->second.begin(), found->second.end(), [](const auto& premise) {
                    return premise.source == environment::Premise::Source::ResetContract;
                });
            if (!reset)
                reporter.send(0, "missing", instance + '\t' + property.name + '\t' +
                              "no initial-state reset can be stated here");
        }
    }

    const namespacet ns(system.symbol_table);
    lowering::ModuleSpecOptions products;
    products.top = task.top->value;
    if (task.clock) products.clockPort = task.clock->value;
    products.outDir = (scratch / "veval").string();
    std::vector<VevalLanding> landings;
    for (const auto& product : lowering::writeModuleSpecs(lowered, ns, products)) {
        VevalLanding landing;
        landing.instance = product.instance;
        landing.depth = product.depth;
        landing.product = fs::absolute(product.path);
        landing.wrapper = product.wrapper;
        landing.clock = product.clock;
        if (const auto found = lowered.premises.find(product.instance); found != lowered.premises.end())
            for (const auto& premise : found->second) {
                VevalLanding::Premise item{premise.shown, {}, {}};
                if (premise.source == environment::Premise::Source::ResetContract) item.reset = reset_premise(premise.predicate);
                else item.clamp = premise.expression;
                landing.premises.push_back(std::move(item));
            }
        for (const auto& assertion : product.assertions) {
            landing.property = assertion.property;
            landing.label = assertion.label;
            landings.push_back(landing);
        }
    }
    return landings;
}

} // namespace crisp::check
