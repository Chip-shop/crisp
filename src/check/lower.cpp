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
#include <lowering/Symbolic/CombinationalDefinitions.h>
#include <lowering/connectivity/ConnectionMap.h>
#include <lowering/output/WriteLocalSpecs.h>

#include <ebmc/transition_system.h>
#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/namespace.h>
#include <verilog/verilog_bits.h>

#include <algorithm>
#include <fstream>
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

frontend::ElaboratedDesign elaborate(const front::Task& task) {
    if (!task.top) throw std::runtime_error("veval needs [design] top");
    frontend::ElaborateOptions options;
    for (const auto& file : task.files) options.files.push_back(fs::absolute(file.value).string());
    options.top = task.top->value;
    // As the solver's command line (engine.cpp).
    const bool relaxed = task.rtl_mode.value == front::RtlMode::relaxed;
    options.frontend = task.frontend.value == front::Frontend::native ? "native" : relaxed ? "slang" : "slang-strict";
    options.allowConstantOobRead = relaxed;
    for (const auto& dir : task.includes) options.includePaths.push_back(dir.value.string());
    for (const auto& define : task.defines)
        options.defines.push_back(define.value.name + (define.value.value ? "=" + *define.value.value : ""));
    auto design = frontend::ElaboratedDesign::elaborate(options);
    // veval can retry rejected designs natively to recover local checks.
    if (!relaxed && design.slangRefused)
        throw std::runtime_error("rtl-mode strict: Slang rejected the design; veval cannot use the native fallback");
    return design;
}

unsigned width(const exprt& e) {
    if (e.type().id() == ID_bv) return e.type().get_size_t(ID_width);
    const auto n = verilog_bits_opt(e.type());
    return n && *n > 0 && *n <= 65535 ? n->to_ulong() : 0;
}

std::string leaf(const exprt& e) {
    if (e.id() == ID_member) {
        const auto& m = to_member_expr(e);
        const auto base = leaf(m.struct_op());
        return base.empty() ? base : base + "." + id2string(m.get_component_name());
    }
    if (e.id() != ID_symbol) return {};
    return frontend::displayName(id2string(to_symbol_expr(e).get_identifier()));
}

// Prefix expressions within TSV fields. Reject unsupported operations as a
// unit, including width-changing casts and nonconstant slice positions.
std::string term(const exprt& e, const std::string& prefix, unsigned depth = 0) {
    const auto w = width(e);
    if (!w || depth > 8) return {};
    const auto size = std::to_string(w) + ":";
    const auto name = leaf(e);
    if (name.compare(0, prefix.size(), prefix) == 0 && name.find(".$") == name.npos &&
        name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.$[]") == name.npos)
        return "net:" + size + name.substr(prefix.size());
    if (e.id() == ID_constant && w <= 8) {
        const auto k = numeric_cast<unsigned>(e);
        if (k) return "const:" + size + std::to_string(*k);
    }
    if (e.operands().empty()) return {};
    const auto& a = e.operands()[0];
    // A port can be rebuilt from every field of a packed record.
    if (e.id() == ID_concatenation && a.id() == ID_member) {
        const auto& root = to_member_expr(a).struct_op();
        if (root.type().id() != ID_struct || !root.type().get_bool(ID_packed)) return {};
        const auto& fields = to_struct_type(root.type()).components();
        if (fields.size() != e.operands().size() || width(root) != w) return {};
        for (std::size_t i = 0; i < fields.size(); ++i) {
            const auto& part = e.operands()[i];
            if (part.id() != ID_member || to_member_expr(part).struct_op() != root ||
                to_member_expr(part).get_component_name() != fields[i].get_name()) return {};
        }
        return term(root, prefix, depth + 1);
    }
    const auto x = term(a, prefix, depth + 1);
    if (x.empty()) return {};
    if (e.id() == ID_typecast && width(a) == w) return x;
    if ((e.id() == ID_not || e.id() == ID_bitnot) && w == 1) return "not " + x;
    if (e.operands().size() != 2) return {};
    const auto& b = e.operands()[1];
    if (e.id() == ID_extractbits || e.id() == ID_extractbit) {
        const auto i = numeric_cast<unsigned>(b);
        if (i && *i == 0 && w == width(a)) return x;
        if (i && w <= width(a) && *i <= width(a) - w)
            return "slice:" + size + std::to_string(*i) + " " + x;
    }
    const auto y = term(b, prefix, depth + 1);
    if (y.empty() || width(a) != width(b) || w != 1) return {};
    if (e.id() == ID_equal || e.id() == ID_notequal)
        return (e.id() == ID_equal ? "eq " : "not eq ") + x + " " + y;
    if ((e.id() == ID_and || e.id() == ID_bitand) && width(a) == 1) return "and " + x + " " + y;
    return {};
}

} // namespace

void write_routes(const front::Task& task, const fs::path& path) {
    auto design = elaborate(task);
    const auto& system = design.transitionSystem();
    const auto aliases = lowering::signalAliases(system);
    const lowering::symbolic::CombinationalDefinitions definitions(system, aliases);
    const auto prefix = task.top->value + ".";
    std::set<std::string> requested, records;
    for (const auto& o : task.obligations)
        for (const auto& c : o.cuts) requested.insert(prefix + c.value);
    auto emit = [&](const std::string& pin, unsigned w, const exprt& value, bool step) {
        // A step samples the entire guard and RHS one clock earlier.
        auto visit = [&](auto& self, const exprt& e, const std::string& guard, unsigned depth) -> void {
            if (width(e) != w || !w || depth > 3) return;
            if (e.id() == ID_if) {
                const auto& mux = to_if_expr(e);
                const auto g = term(mux.cond(), prefix);
                if (g.empty() || width(mux.cond()) != 1) return;
                const auto base = guard.empty() ? "" : "and " + guard + " ";
                self(self, mux.true_case(), base + g, depth + 1);
                self(self, mux.false_case(), base + "not " + g, depth + 1);
                return;
            }
            const auto rhs = term(e, prefix);
            if (rhs.empty() || leaf(e) == pin || (step && e.id() == ID_constant)) return;
            records.insert(std::string(step ? "step\t" : "route\t") + pin.substr(prefix.size()) + "\t" +
                std::to_string(w) + "\t" + (guard.empty() ? "true" : guard) + "\t" + rhs);
        };
        visit(visit, value, "", 0);
    };
    const auto key = [&](const irep_idt& id) { return aliases.count(id) ? aliases.at(id) : id; };
    std::multimap<irep_idt, std::string> targets;
    for (const auto& [id, symbol] : system.symbol_table.symbols) {
        const auto pin = frontend::displayName(id2string(id));
        if (requested.count(pin)) targets.emplace(key(id), pin);
    }
    for (const auto& edge : lowering::connectionMap(system))
        for (const auto& binding : edge.bindings) {
            const auto pin = leaf(binding.port);
            if (binding.isOutput) continue;
            if (!requested.count(pin)) continue;
            const auto& actual = binding.parentExpr;
            const auto w = width(binding.port);
            if (actual.id() == ID_symbol) {
                const auto& root = to_symbol_expr(actual);
                const auto expanded = definitions.expand({root}, edge.instance, [&](const symbol_exprt& s) {
                    return s.get_identifier() != root.get_identifier();
                });
                if (!expanded.empty()) emit(pin, w, expanded.begin()->second, false);
            }
            emit(pin, w, actual, false);
        }
    // Include top-level equations without a child binding. Full expansion
    // can also decline a mux when only one arm is printable.
    std::vector<const exprt*> pending{&system.trans_expr.trans(), &system.trans_expr.invar()};
    while (!pending.empty()) {
        const auto& e = *pending.back();
        pending.pop_back();
        if (e.id() == ID_and) {
            for (const auto& op : e.operands()) pending.push_back(&op);
        } else if (e.id() == ID_equal) {
            const auto& eq = to_equal_expr(e);
            // Slang can cast both sides of a Boolean port binding to bit[0:0].
            const auto& lhs = eq.lhs().id() == ID_typecast && width(eq.lhs()) == width(to_typecast_expr(eq.lhs()).op())
                ? to_typecast_expr(eq.lhs()).op() : eq.lhs();
            const bool step = lhs.id() == ID_next_symbol;
            if (!step && lhs.id() != ID_symbol) continue;
            const auto range = targets.equal_range(key(lhs.get(ID_identifier)));
            for (auto it = range.first; it != range.second; ++it)
                if (step || eq.rhs().id() == ID_if || it->second == leaf(lhs))
                    emit(it->second, width(lhs), eq.rhs(), step);
        }
    }
    // Narrow constants from source assumptions are vocabulary for guard
    // search only. Never turn them into unconditional routing equations.
    for (const auto& p : sva::readProperties(system, design.messageHandler()).properties) {
        if (!p.isAssumption) continue;
        pending.push_back(&p.sentence);
        while (!pending.empty()) {
            const auto& e = *pending.back();
            pending.pop_back();
            if (e.id() == ID_equal && to_equal_expr(e).lhs().id() == ID_extractbits &&
                to_equal_expr(e).rhs().id() == ID_constant) {
                const auto field = term(e, prefix);
                if (!field.empty()) records.insert("control\t" + field);
            }
            for (const auto& op : e.operands()) pending.push_back(&op);
        }
    }
    std::ofstream out(path);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    for (const auto& line : records) out << line << '\n';
    out.close();
}

std::vector<VevalLanding> lower_for_veval(const front::Task& task, const fs::path& scratch, Reporter reporter) {
    auto design = elaborate(task);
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
        return !p.isAssumption && !selected(p.name);
    }), set.properties.end());
    if (design.slangRefused)
        set.properties.erase(std::remove_if(set.properties.begin(), set.properties.end(), [&](const auto& p) {
            if (set.samplingClocks.count(p.name)) return false;
            set.unsupported.push_back({p.name, "its clock is not known, and the design may have several", p.isAssumption});
            return true;
        }), set.properties.end());

    // Announce the assertions in source order; those veval cannot state get a reason.
    std::size_t index = 0;
    for (const auto& property : set.properties)
        if (!property.isAssumption) reporter.send(index++, "pending", property.name);
    for (const auto& item : set.unsupported) {
        if (item.isAssumption || !selected(item.property)) continue;
        reporter.send(index, "pending", item.property);
        reporter.send(index++, "unlowered", "veval cannot encode it: " + item.reason);
    }

    // veval normally prints the normalized formula, where |=> can already
    // be an OR and |-> a property-level "implies". Carry the elaborated
    // implication through the same port/slice substitutions into the product
    // so the local solver can identify its antecedent just as at the top.
    for (auto& property : set.properties) {
        if (property.isAssumption || sva::hasLocalVariables(property.sentence)) continue;
        if (auto sentence = local_implication(property.original)) property.sentence = std::move(*sentence);
    }

    const auto lowered = lowering::lowerDesign(design, set);
    const auto& edges = lowered.edges;
    // Say why an assertion that arrives somewhere is checked nowhere.
    std::map<std::string, std::string> refused;
    for (const auto& landing : lowered.landings)
        if (!landing.isAssumption) {
            const auto [known, isNew] = refused.emplace(landing.property, landing.refusal);
            if (!isNew && landing.refusal.empty()) known->second.clear();
        }
    index = 0;
    for (const auto& property : set.properties) {
        if (property.isAssumption) continue;
        if (const auto found = refused.find(property.name); found != refused.end() && !found->second.empty())
            reporter.send(index, "unlowered", "no landing: " + found->second);
        ++index;
    }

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
        if (!landing.isAssumption && landing.refusal.empty()) checked.emplace(landing.edge->instance, landing.edge);

    // What a check does without. An assumption that cannot be stated at a
    // checked instance is missing there, and so is a reset contract that gives
    // no premise; the explanation must say so.
    std::map<std::pair<std::string, std::string>, std::string> refusals;
    for (const auto& landing : lowered.landings)
        refusals.emplace(std::pair(landing.property, landing.edge->instance), landing.refusal);
    std::map<std::string, std::string> missing;
    const auto lacks = [&](const std::string& instance, const std::string& assumption, const std::string& reason) {
        auto& text = missing[instance];
        text += (text.empty() ? "; checked without assumption " : ", ") + assumption + " (" + reason + ")";
    };
    using environment::Premise;
    const auto contracts = [&](const std::string& instance) {
        std::vector<const Premise*> result;
        if (const auto found = lowered.premises.find(instance); found != lowered.premises.end())
            for (const auto& premise : found->second)
                if (premise.source == Premise::Source::ResetContract) result.push_back(&premise);
        return result;
    };
    std::map<std::string, bool> assumptions; // whether it is a reset contract
    for (const auto& property : set.properties)
        if (property.isAssumption) assumptions.emplace(property.name, property.isResetContract);
    for (const auto& [name, isContract] : assumptions)
        for (const auto& [instance, edge] : checked) {
            const auto found = refusals.find({name, instance});
            if (isContract) {
                if (contracts(instance).empty()) lacks(instance, name, "no initial-state reset can be stated here");
            } else if (found == refusals.end()) lacks(instance, name, "arrives blocked");
            else if (!found->second.empty()) lacks(instance, name, found->second);
        }

    // The input port of an instance that is on a net of the design.
    const auto input = [&](const lowering::InstanceEdge& edge, const auto& matches) {
        const auto prefix = edge.instance + ".";
        for (const auto& binding : edge.bindings) {
            const auto shown = strip(id2string(binding.port.get_identifier()));
            if (binding.isOutput || shown.compare(0, prefix.size(), prefix) != 0) continue;
            const auto port = shown.substr(prefix.size());
            if (edge.ports.count(port) && matches(port, net(shown))) return port;
        }
        return std::string{};
    };
    const auto inputOn = [&](const lowering::InstanceEdge& edge, const std::string& signal) {
        return input(edge, [&](const auto&, const auto& on) { return on == signal; });
    };

    const namespacet ns(system.symbol_table);
    lowering::ModuleSpecOptions products;
    products.top = task.top->value;
    products.outDir = (scratch / "veval").string();
    // Sample a product where the flops of the instance step with the source
    // properties: at the port on their clock, whatever its name is. A port on
    // another net, such as a gated clock, is not that clock.
    std::string sampled;
    if (!clocks.empty()) sampled = *clocks.begin();
    else if (task.clock) sampled = net(task.top->value + "." + task.clock->value);
    for (const auto& [instance, edge] : checked) {
        // Without a net, all flops step together: find a clock by its name.
        const auto port = !sampled.empty() ? inputOn(*edge, sampled) : input(*edge, [](const auto& name, const auto&) {
            return name == "clock" || name.compare(0, 3, "clk") == 0;
        });
        if (!port.empty()) products.clockPorts.emplace(instance, port);
    }
    std::vector<VevalLanding> landings;
    for (const auto& product : lowering::writeModuleSpecs(lowered, ns, products)) {
        VevalLanding landing;
        landing.instance = product.instance;
        landing.depth = product.depth;
        landing.product = fs::absolute(product.path);
        landing.wrapper = product.wrapper;
        landing.missing = missing[product.instance];
        // [design] reset NAME (spec 25, 2.4.5): the port on the net of the top's NAME gets the reset.
        if (task.reset) {
            const auto& reset = task.reset->value;
            const auto port = inputOn(*checked.at(product.instance), net(task.top->value + "." + reset.signal));
            if (port.empty())
                landing.missing += "; checked without reset: no input of " + product.instance + " is connected to " + reset.signal;
            else landing.reset = front::Reset{port, reset.polarity};
            // Opposite resets would leave no initial state, and prove anything.
            for (const auto* contract : contracts(product.instance))
                if (const auto other = reset_premise(contract->predicate);
                    other && other->signal == port && other->polarity != reset.polarity)
                    landing.unsupported = "two different resets (" + other->signal + " and " + port + ")";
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
