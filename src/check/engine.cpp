#include "engine.hpp"
#include "certify.hpp"
#include "ic3/circuit.hpp"
#include "sha256.hpp"
#include "vacuity.hpp"
#include "wave.hpp"
#include "witness.hpp"

#include <aiger/aiger_language.h>
#include <btor/btor_language.h>
#include <ebmc/bmc.h>
#include <ebmc/build_transition_system.h>
#include <ebmc/ebmc_error.h>
#include <ebmc/ebmc_version.h>
#include <ebmc/format_hooks.h>
#include <ebmc/hwmcc_witness.h>
#include <ebmc/instrument_buechi.h>
#include <ebmc/instrument_past.h>
#include <ebmc/netlist.h>
#include <ebmc/output_aiger.h>
#include <ebmc/property_checker.h>
#include <ebmc/resident_session.h>
#include <ebmc/witness_lasso.h>
#include <langapi/mode.h>
#include <solvers/prop/literal_expr.h>
#include <temporal-logic/normalize_property.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-netlist/netlist.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/next_symbol.h>
#include <util/arith_tools.h>
#include <util/config.h>
#include <util/exception_utils.h>
#include <util/expr_iterator.h>
#include <util/format_expr.h>
#include <util/json.h>
#include <util/symbol.h>
#include <util/ui_message.h>
#include <verilog/cutpoints.h>
#include <verilog/settle_disable_iff.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_bits.h>
#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_language.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>
#include <slang-to-ebmc/slang_frontend.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

#include <unistd.h>

namespace crisp::check {

// EBMC's property lowering and checker consult the registry too, not only resident sessions.
[[maybe_unused]] static const bool slang_registered = (slang_register_frontend(), true);

std::string find_on_path(const std::string& program) {
    const char* path = std::getenv("PATH");
    std::string_view list = path ? path : "";
    while (true) {
        const auto end = list.find(':');
        const auto dir = list.substr(0, end);
        const auto file = (dir.empty() ? std::filesystem::path(".") : std::filesystem::path(dir)) / program;
        if (::access(file.c_str(), X_OK) == 0 && std::filesystem::is_regular_file(file))
            return std::filesystem::absolute(file).string();
        if (end == list.npos) return {};
        list.remove_prefix(end + 1);
    }
}

std::string missing_spot_detail(const front::Task& task, const std::string& assumption) {
    std::string where;
    if (const auto& source = task.mode.source)
        where = source->file.string() + ":" + std::to_string(source->line) + ": ";
    return where + "[options] mode " + std::string(front::spelling(task.mode.value)) +
           ": ltl2tgba not found in PATH; the temporal assumption " + assumption +
           " needs it; install Spot (https://spot.lre.epita.fr/install.html) or add its bin directory to PATH";
}

namespace {
namespace fs = std::filesystem;
using front::Mode;
using front::Undriven;
using Property = ebmc_propertiest::propertyt;

// When EBMC's witness certification makes a property INCONCLUSIVE, it prints
// one status line "<property>: witness-certification: inconclusive
// reason=<tag>" (docs/ref/ebmc-witness-certification-reasons.md), which
// Crisp does not print. Note the latest tag per property; every message
// still reaches the console handler unchanged.
class CertificationNotes : public ui_message_handlert {
public:
    using ui_message_handlert::ui_message_handlert;

    // The tag of PROPERTY's latest certification INCONCLUSIVE, if any.
    std::optional<std::string> reason(const irep_idt& property) const {
        const auto found = tags_.find(id2string(property));
        if (found == tags_.end()) return shared_out_of_memory_ ? std::optional<std::string>("out of memory") : std::nullopt;
        return found->second;
    }
    // EBMC reported an error, e.g. an SMT2 query out of memory (spec 52: a resident answer is then not used).
    bool failed() const { return failed_; }
    const std::vector<std::string>& warnings() const { return warnings_; }

protected:
    void print(unsigned level, const std::string& message) override {
        note(level, message);
        ui_message_handlert::print(level, message);
    }
    void print(unsigned level, const std::string& message, const source_locationt& location) override {
        note(level, message);
        ui_message_handlert::print(level, message, location);
    }

private:
    void note(unsigned level, const std::string& message) {
        if (level == messaget::M_ERROR) failed_ = true;
        if (level == messaget::M_WARNING) warnings_.push_back(message);
        static constexpr std::string_view marker = ": witness-certification: inconclusive reason=";
        if (level != messaget::M_STATUS) return;
        // EBMC's shared BMC solve (bmc.cpp, e.g. the k-induction base) names no property.
        if (message == "solver ran out of memory") shared_out_of_memory_ = true;
        static constexpr std::string_view memory = ": solver ran out of memory";
        if (message.size() > memory.size() && message.compare(message.size() - memory.size(), memory.size(), memory) == 0) {
            tags_[message.substr(0, message.size() - memory.size())] = "out of memory";
            return;
        }
        const auto at = message.find(marker);
        if (at == std::string::npos || at == 0) return;
        const auto tag = message.substr(at + marker.size());
        if (tag.empty() || tag.find_first_not_of("abcdefghijklmnopqrstuvwxyz-") != std::string::npos) return;
        tags_[message.substr(0, at)] = tag;
    }

    std::map<std::string, std::string> tags_;
    std::vector<std::string> warnings_;
    bool failed_ = false, shared_out_of_memory_ = false;
};

// EBMC lowers this assumption through Spot's ltl2tgba (instrument_buechi):
// anything but an always over a property without temporal operators.
bool needs_buechi(const exprt& assumption) {
    const auto id = assumption.id();
    return !((id == ID_sva_always || id == ID_G || id == ID_AG) &&
             !has_temporal_operator(to_unary_expr(assumption).op()));
}

std::string reset_expression(const front::Reset& reset, const std::string& top) {
    return (reset.polarity == front::Polarity::low ? "!" : "") + top + "." + reset.signal;
}

// Crisp adds the reset logic itself, after the cuts, so no --reset tells Slang which reset the model gets. Every
// elaboration, per check or for a resident session, says it here first. Without a top, apply_reset() chooses the module.
void announce_reset(const front::Task& task) {
    slang_initial_reset(task.reset && task.top ? reset_expression(task.reset->value, task.top->value) : "");
}

std::string slang_frontend_arg(const front::Task& task) {
    if (front::model_task(task) || task.frontend.value != front::Frontend::slang) return {};
    return task.rtl_mode.value == front::RtlMode::strict ? "slang-strict" : "slang";
}

using ClockMode = resident_open_optionst::clock_modet;

ClockMode clock_mode(const front::Task& task) {
    if (task.multi_clock.value == front::MultiClock::on) return ClockMode::multi;
    // Only an explicit BMC depth can bound event slots.
    if (task.multi_clock.value == front::MultiClock::off || task.mode.value != Mode::bmc ||
        !task.depth || !task.depth->source)
        return ClockMode::single;
    return ClockMode::auto_mode;
}

cmdlinet command_line(const front::Task& task, std::string* shown = nullptr, EngineRun operation = EngineRun::discover) {
    std::vector<std::string> args{"crisp"};
    // Spec 50: EBMC reads a BTOR2 or AIGER model by its extension, as its CLI does.
    if (!front::model_task(task)) {
        args.push_back("--systemverilog");
        const auto fe = slang_frontend_arg(task);
        const auto clocks = fe.empty() ? ClockMode::single : clock_mode(task);
        // Relaxed Slang needs this flag to retry constant packed reads with native EBMC.
        if (task.rtl_mode.value == front::RtlMode::relaxed && !task.four_state.value && clocks != ClockMode::multi)
            args.push_back("--allow-constant-oob-read");
        // Event slots exclude --undriven. EBMC defaults to seq, and the
        // reporting callback still enforces undriven error.
        if (!task.four_state.value && (clocks == ClockMode::single || task.undriven.value == Undriven::constant))
            args.insert(args.end(), {"--undriven", task.undriven.value == Undriven::constant ? "const" : "seq"});
        if (!fe.empty()) {
            const auto mode = clocks == ClockMode::single ? "single" : clocks == ClockMode::multi ? "multi" : "auto";
            args.insert(args.end(), {"--frontend", fe, "--slang-clock-mode", mode});
            if (needs_clock_aliases(task)) args.push_back("--clock-aliases");
            // EBMC collects settled slot values and edges only for event models.
            if (clocks != ClockMode::single) args.push_back("--trace");
        }
    }
    if (task.four_state.value) args.push_back("--four-state");
    if (task.clock_gate_contract) {
        const auto& contract = task.clock_gate_contract->value;
        const auto path = task.salt_file.parent_path() / contract.file;
        args.insert(args.end(), {"--clock-gate-contract", path.string()});
        if (contract.start_reset) args.push_back("--clock-gate-start-reset");
    }
    for (const auto& dir : task.includes) args.insert(args.end(), {"-I", dir.value.string()});
    for (const auto& item : task.defines) {
        const auto& define = item.value;
        args.insert(args.end(), {"-D", define.name + (define.value ? "=" + *define.value : "")});
    }
    if (task.top) args.insert(args.end(), {"--top", task.top->value});
    switch (task.mode.value) {
    case Mode::automatic:
    case Mode::bdd: args.push_back("--bdd"); break;
    case Mode::pdr: args.push_back("--new-ic3"); break;
    case Mode::simulate: throw std::logic_error("mode simulate runs Verilator");
    case Mode::compose: throw std::logic_error("mode compose runs each obligation in its own engine run");
    case Mode::kind:
    case Mode::bmc:
        if (task.depth->value > std::numeric_limits<unsigned>::max())
            throw std::runtime_error("depth exceeds the maximum EBMC can represent");
        args.insert(args.end(), {"--bound", std::to_string(task.depth->value)});
        if (task.mode.value == Mode::kind) args.push_back("--k-induction");
        if (task.level.value == front::Level::bit) args.push_back("--aig");
        // Word-level SMT, which keeps arrays such as memories unflattened (schedule 2.23: SAT on a constant array).
        if (task.level.value == front::Level::word) args.push_back(front::sat_backend(task) ? "--minisat" : "--yices");
        break;
    }
    // Spec 47: an obligation checks one property of the whole design, often with
    // cut nets; EBMC reduces the model to the cone of that property and of every
    // assumption, which includes the injected lemmas (ebmc/k_induction.cpp).
    // PDR and local k-induction checks also solve one property at a time.
    // New IC3 and k-induction take --coi-seed (E49b), which also drops the general
    // constraints not connected to that cone and certifies refutations on the full model.
    // CRISP_COMPOSE_COI=plain|off is a hidden switch for the make-test parity cases only.
    // EBMC takes --coi-seed only on Verilog input.
    const bool primary = operation == EngineRun::solve_primary || operation == EngineRun::search;
    const bool single = task.mode.value == Mode::pdr || (primary && task.mode.value == Mode::kind);
    if (!task.obligations.empty() || (single && !front::model_task(task))) {
        const char* switch_value = std::getenv("CRISP_COMPOSE_COI");
        const std::string cone = switch_value ? switch_value : "";
        const bool seed = task.mode.value == Mode::pdr || task.mode.value == Mode::kind;
        if (cone != "off") args.push_back(seed && cone != "plain" ? "--coi-seed" : "--coi");
        if (seed && cone != "off" && !task.certify.value && !front::model_task(task)) {
            const auto* setting = std::getenv("CRISP_COI_LAZY_ASSUMPTIONS");
            if (setting && (std::string_view(setting) == "contained" || std::string_view(setting) == "empty"))
                args.insert(args.end(), {"--coi-lazy-assumptions", "--coi-lazy-assumptions-seed", setting});
        }
    }
    if (operation == EngineRun::search) {
        args.push_back("--finite-prefix");
        // IC3 reconstructs the finite trace only on request.
        if (task.mode.value == Mode::pdr) args.push_back("--trace");
    }
    for (const auto& file : task.files) args.push_back(file.value.string());
    if (shown)
        for (std::size_t i = 1; i < args.size(); ++i) *shown += (i > 1 ? " " : "") + args[i];
    std::vector<const char*> argv;
    for (const auto& arg : args) argv.push_back(arg.c_str());
    cmdlinet cmd;
    if (cmd.parse(argv.size(), argv.data(),
                  "I:D:(systemverilog)(top):(bdd)(new-ic3)(bound):(k-induction)(aig)(yices)(minisat)(undriven):(finite-prefix)"
                  "(coi-lazy-assumptions)(coi-lazy-assumptions-seed):"
                  "(allow-constant-oob-read)(coi)(coi-seed)(frontend):(checked-property):(show-properties)"
                  "(slang-clock-mode):(slang-multi-clock)(four-state)(trace)(clock-aliases)"
                  "(clock-gate-contract):(clock-gate-start-reset)") ||
        config.set(cmd))
        throw std::runtime_error("EBMC rejected the task options");
    return cmd;
}

// Disable the assertions that no PATTERN selects, as EBMC's --property does.
// Assumptions stay in effect. Every PATTERN must select an assertion.
void select_properties(const front::Task& task, ebmc_propertiest& properties) {
    std::vector<bool> used(task.properties.size(), false);
    for (auto& p : properties.properties) {
        if (p.is_assumption()) continue;
        const auto name = id2string(p.name);
        bool selected = false;
        for (std::size_t i = 0; i < task.properties.size(); ++i) {
            if (pattern_matches(task.properties[i].value, name)) selected = used[i] = true;
        }
        if (!selected) p.disable();
    }
    for (std::size_t i = 0; i < task.properties.size(); ++i) {
        if (used[i]) continue;
        const auto& pattern = task.properties[i];
        const auto& source = pattern.source.value();
        throw std::runtime_error("crisp: " + source.file.string() + ":" + std::to_string(source.line) +
                                 ": [options] properties: pattern '" + pattern.value +
                                 "' matches no assertion");
    }
}

// Name the assertions that a run with exact [options] properties uses: its targets, the lemmas that it assumes and
// the steps of its certificate. Slang then sends the design to native EBMC only for an unsupported one of these.
void name_checked(cmdlinet& cmd, const front::Task& task, const ObligationInputs& obligation) {
    std::vector<std::string> names;
    for (const auto& pattern : task.properties) {
        if (pattern.value.find_first_of("*?") != std::string::npos) return; // it may select any assertion
        names.push_back(pattern.value);
    }
    if (names.empty()) return;
    names.insert(names.end(), obligation.assume.begin(), obligation.assume.end());
    if (obligation.past) names.insert(names.end(), obligation.past->begin(), obligation.past->end());
    for (const auto& step : obligation.certification.steps) names.push_back(step.property);
    for (const auto& name : names) cmd.set("checked-property", name);
}

[[noreturn]] void reset_error(const front::Setting<front::Reset>& reset, const std::string& detail) {
    const auto& source = reset.source.value();
    throw std::runtime_error("crisp: " + source.file.string() + ":" + std::to_string(source.line) +
                             ": reset '" + reset.value.signal + "' " + detail);
}

class Verilog : public verilog_ebmc_languaget {
public:
    using verilog_ebmc_languaget::verilog_ebmc_languaget;

    void apply_reset(const front::Task& task, transition_systemt& system) {
        const auto& reset = *task.reset;
        const auto& name = reset.value.signal;
        const auto prefix = id2string(system.main_symbol->name) + ".";
        std::string top = task.top ? task.top->value : "";
        if (!task.top) {
            // Match the existing reset lookup among EBMC's default top-level modules.
            for (const auto& entry : system.symbol_table.symbols) {
                const auto& symbol = entry.second;
                if (symbol.type.id() != ID_verilog_module_instance ||
                    id2string(symbol.name) != prefix + id2string(symbol.base_name) ||
                    !system.symbol_table.lookup(id2string(symbol.name) + "." + name))
                    continue;
                if (!top.empty()) reset_error(reset, "is ambiguous among top-level modules; specify top");
                top = id2string(symbol.base_name);
            }
            if (top.empty()) reset_error(reset, "does not exist in any top-level module");
        }

        const auto& module = system.symbol_table.lookup_ref(verilog_module_symbol(top));
        const auto& ports = to_module_type(module.type).ports();
        const auto port = std::find_if(ports.begin(), ports.end(), [&](const auto& item) {
            return item.base_name() == name;
        });
        if (port == ports.end()) {
            const auto* symbol = system.symbol_table.lookup(prefix + top + "." + name);
            if (!symbol) reset_error(reset, "does not exist in " + top);
            const char* kind = symbol->is_state_var || symbol->is_lvalue ? "a register" :
                               symbol->is_macro ? "a constant" : "an internal signal";
            reset_error(reset, std::string("is ") + kind + ", not an input of " + top);
        }
        if (port->direction() != ID_input)
            reset_error(reset, "is an " + id2string(port->direction()) + " port, not an input of " + top);

        const auto width = verilog_bits_opt(port->type());
        if (!width)
            reset_error(reset, "is an input of " + top + " with no fixed bit width; expected a 1-bit input");
        if (*width != 1)
            reset_error(reset, "is a " + integer2string(*width) + "-bit input of " + top +
                               "; expected a 1-bit input");

        // Use EBMC's --reset implementation after validating the elaborated port.
        create_reset_logic(reset_expression(reset.value, top), system);
    }
};

struct UndrivenError {};

void assume(Property& p) {
    p.pinned_assumption = true;
    p.original_expr = sva_assume_exprt{p.original_expr};
    p.assumed();
}

// Spec 47 rule 4: a proved lemma holds on every chip trace, so the using
// obligation assumes it. EBMC keeps an assertion's condition as its value and
// an assumption's as sva_assume(condition), with the same normalized form.
// Returns why each lemma that cannot be assumed is refused: it is not an assertion of the elaborated design, or
// EBMC marked it unsupported (its expression is then a placeholder).
std::vector<std::string> assume_lemmas(ebmc_propertiest& properties, const std::vector<std::string>& lemmas) {
    std::vector<std::string> missing;
    std::set<std::string> injected;
    for (const auto& name : lemmas) {
        if (!injected.insert(name).second) continue; // a repeated lemma is assumed once
        const auto found = std::find_if(properties.properties.begin(), properties.properties.end(), [&](const Property& p) {
            return !p.is_assumption() && id2string(p.name) == name;
        });
        if (found == properties.properties.end()) {
            missing.push_back(name + " is not an assertion of the elaborated design");
            continue;
        }
        if (!found->is_unknown()) {
            missing.push_back(name + ": " + found->status_as_string());
            continue;
        }
        assume(*found);
    }
    return missing;
}

// The proof of a circular composition may assume a property only up to the current cycle (`now') or before it (`past').
// An EBMC assumption holds in later cycles as well, so state the target as "it holds in every cycle before which all
// of them held", with one register for the past. Returns why this is not possible.
std::vector<std::string> assume_history(transition_systemt& system, ebmc_propertiest& properties,
                                        const std::string& target, const std::vector<std::string>& now,
                                        const std::vector<std::string>& past, message_handlert& messages) {
    std::map<std::string, exprt> holds; // by property, in one cycle
    holds[target];
    for (const auto* names : {&now, &past})
        for (const auto& name : *names) holds[name];
    std::vector<std::string> missing;
    Property* goal = nullptr;
    for (auto& [name, expr] : holds) {
        const auto found = std::find_if(properties.properties.begin(), properties.properties.end(), [&](const Property& p) {
            return !p.is_assumption() && id2string(p.name) == name;
        });
        if (found == properties.properties.end() || !found->is_unknown()) {
            missing.push_back(name + (found == properties.properties.end() ? " is not an assertion of the elaborated design"
                                                                           : ": " + found->status_as_string()));
            continue;
        }
        if (name == target) goal = &*found;
        ebmc_propertiest single;
        single.properties.push_back(*found);
        if (needs_buechi(found->normalized_expr)) {
            // EBMC names a monitor after its property, and the target gets one more when it is checked.
            auto symbol = system.symbol_table.lookup_ref(found->identifier);
            symbol.name = "crisp::past::" + id2string(found->identifier);
            single.properties.front().identifier = symbol.name;
            if (system.symbol_table.add(symbol)) throw std::logic_error("duplicate " + id2string(symbol.name));
            instrument_buechi(system, single, true, messages);
        }
        const auto& always = single.properties.front().normalized_expr;
        if ((always.id() == ID_sva_always || always.id() == ID_G || always.id() == ID_AG) &&
            !has_temporal_operator(to_unary_expr(always).op()))
            expr = to_unary_expr(always).op();
        else missing.push_back(name + " is not a safety property, which a proof with past needs");
    }
    if (!missing.empty()) return missing;

    auxiliary_symbolt state{"crisp::past", bool_typet{}, system.main_symbol->mode};
    state.module = system.main_symbol->name;
    state.is_state_var = true;
    const auto held = state.symbol_expr();
    if (system.symbol_table.add(std::move(state))) throw std::logic_error("duplicate crisp::past");
    exprt::operandst current{held}, history{held};
    for (const auto& name : now) {
        current.push_back(holds.at(name));
        history.push_back(holds.at(name));
    }
    for (const auto& name : past) history.push_back(holds.at(name));
    const equal_exprt next{next_symbol_exprt{held}, conjunction(history)};
    auto& trans = system.trans_expr;
    const equal_exprt initial{held, true_exprt{}};
    trans.init() = and_exprt{trans.init(), initial};
    trans.trans() = and_exprt{trans.trans(), next};
    system.complete_monitors.push_back({initial, next, held.identifier()});
    goal->normalized_expr = normalize_property(sva_always_exprt{implies_exprt{conjunction(current), holds.at(target)}});
    return {};
}

// Spec 47 section 3 / EBMC E47: free each cut net as a fresh input of its
// width in every cycle, after elaboration and before the reset logic. This is
// the only place Crisp binds to E47. Each cut net is sent as a "cut" event
// ("<name>:<width> state|net", in EBMC's order). A pattern EBMC cannot apply is
// sent as "cut-error" with EBMC's message, an input error (exit 2). Returns
// false when the obligation cannot be checked.
bool apply_cuts(transition_systemt& system, const front::Task& task, const std::vector<std::string>& patterns,
                Reporter reporter, message_handlert& messages, std::vector<cutpointt>* applied = nullptr) {
    if (patterns.empty()) return true;
    // Protect the top clock and reset and every binding used to mask a cold sample.
    std::vector<std::string> protected_names;
    const auto prefix = id2string(system.main_symbol->name) + ".";
    for (const auto& entry : system.symbol_table.symbols) {
        const auto& symbol = entry.second;
        if (symbol.location.get_bool("reset_masked_port"))
            protected_names.push_back(id2string(symbol.display_name()));
        for (const auto& port : symbol.location.find("reset_masked_ports").get_sub())
            protected_names.push_back(id2string(port.id()));
        if (symbol.type.id() != ID_verilog_module_instance || id2string(symbol.name) != prefix + id2string(symbol.base_name))
            continue;
        for (const auto* signal : {task.clock ? &task.clock->value : nullptr,
                                   task.reset ? &task.reset->value.signal : nullptr})
            if (signal) protected_names.push_back(id2string(symbol.base_name) + "." + *signal);
    }
    try {
        const auto cuts = apply_cutpoints(system, patterns, protected_names, messages);
        for (const auto& cut : cuts) reporter.send(0, "cut", cut.to_string());
        if (applied) *applied = cuts;
    } catch (const cutpoint_errort& error) {
        reporter.send(0, "cut-error", error.message);
        return false;
    }
    return true;
}

// Instance names as EBMC prints them, for example top.u_dut.lane[3].alu.
std::vector<std::string> module_instances(const transition_systemt& system) {
    std::vector<std::string> names;
    for (const auto& entry : system.symbol_table.symbols) {
        const auto& symbol = entry.second;
        if (symbol.type.id() == ID_verilog_module_instance) names.push_back(id2string(symbol.display_name()));
    }
    std::sort(names.begin(), names.end());
    return names;
}

ebmc_propertiest single_target(const ebmc_propertiest& batch, const Property& target) {
    ebmc_propertiest query;
    for (const auto& p : batch.properties)
        if (p.is_assumption()) query.properties.push_back(p);
    query.properties.push_back(target);
    return query;
}

} // namespace

static std::optional<trans_tracet> reconstruct_counterexample(
    const cmdlinet& cmd, const transition_systemt& system, const ebmc_propertiest& batch, const Property& property,
    message_handlert& messages) {
    auto target = single_target(batch, property);
    auto& goal = target.properties.back();
    goal.unknown();
    goal.witness_certificate = Property::witness_certificatet::NONE;
    goal.witness_trace.reset();
    const auto factory = ebmc_solver_factory(cmd);
    const auto limit = witness_lasso_budget(cmd, std::nullopt);
    if (!limit) return std::nullopt;
    for (std::size_t bound = 1;; bound += std::min(bound, *limit - bound)) {
        auto result = bmc(bound, false, false, false, system, target, factory, messages);
        if (result.status != property_checker_resultt::statust::VERIFICATION_RESULT) break;
        bool reached_bound = false;
        for (auto& p : result.properties) {
            if (p.identifier != property.identifier) continue;
            if (refuted(p) && p.witness_trace) {
                certify_property_witnesses(cmd, system, result, bound, messages);
                if (refuted(p) && p.witness_trace && certified(*p.witness_trace))
                    return std::move(p.witness_trace);
                return std::nullopt;
            }
            reached_bound = p.is_proved_with_bound();
        }
        if (!reached_bound || bound == *limit) break;
    }
    return std::nullopt;
}

bool lazy_elaboration(const front::Task& task) {
    const auto* enabled = std::getenv("CRISP_LAZY_ELAB");
    return enabled && std::string_view(enabled) == "1" && task.top && !slang_frontend_arg(task).empty() &&
           (task.mode.value == Mode::pdr || task.mode.value == Mode::kind) &&
           !task.certify.value && !task.four_state.value && !task.clock_gate_contract && !needs_clock_aliases(task) &&
           task.multi_clock.value != front::MultiClock::on && task.undriven.value == Undriven::seq &&
           task.undriven_overrides.empty();
}

struct Resident {
    std::unique_ptr<resident_sessiont> session;
    ResidentMode mode;
};

namespace {
// Spec 52: the options of command_line(), for one check on the session.
resident_check_requestt resident_request(const front::Task& task, const cmdlinet& cmd) {
    using enginet = resident_check_requestt::enginet;
    const auto mode = task.mode.value;
    const bool bounded = mode == Mode::bmc || mode == Mode::kind;
    resident_check_requestt request;
    request.engine = mode == Mode::pdr ? enginet::NEW_IC3 : mode == Mode::kind ? enginet::K_INDUCTION
                   : task.level.value == front::Level::bit ? enginet::AIG : enginet::BMC;
    if (bounded) request.bound = task.depth->value;
    if (bounded && task.level.value == front::Level::word) request.solver = "yices";
    // Crisp lowers kind and pdr properties through Spot itself (vacuity.cpp check()).
    request.buechi = mode == Mode::kind || mode == Mode::pdr;
    request.coi = cmd.isset("coi");
    request.coi_seed = cmd.isset("coi-seed");
    request.lazy_assumptions = cmd.isset("coi-lazy-assumptions");
    request.lazy_assumptions_seed = cmd.value_opt("coi-lazy-assumptions-seed");
    request.finite_prefix = cmd.isset("finite-prefix");
    for (const auto& pattern : task.properties) request.properties.push_back(pattern.value);
    return request;
}

verilog_undriven_overridest overrides(const front::Task& task) {
    verilog_undriven_overridest result;
    for (const auto& setting : task.undriven_overrides)
        result.emplace(setting.value.signal, setting.value.mode == front::Undriven::constant
                                    ? verilog_undriven_modet::CONST : verilog_undriven_modet::SEQ);
    return result;
}

template <typename T> T answer(std::variant<T, resident_errort> result) {
    if (auto* error = std::get_if<resident_errort>(&result)) throw std::runtime_error(error->message);
    return std::move(std::get<T>(result));
}

// check_assertions on the session: EBMC's verdicts and certified witnesses for
// the batch of model(request), reported in the symbols of the check.
void check_resident(resident_sessiont& session, const resident_check_requestt& request, transition_systemt& model,
                    ebmc_propertiest& batch, message_handlert& messages, const ReportOriginal& report) {
    auto result = answer(session.check(request, messages));
    std::map<irep_idt, resident_propertyt*> found;
    for (auto& checked : result.properties) found.emplace(checked.identifier, &checked);
    for (auto& p : batch.properties) {
        if (p.is_disabled()) continue;
        auto& checked = *found.at(p.identifier);
        p.status = checked.status;
        p.failure_reason = checked.reason;
        if (checked.bound) p.bound = *checked.bound;
        p.witness_certificate = checked.certificate;
        p.witness_trace = std::move(checked.witness_trace);
    }
    const auto top = model.main_symbol->name;
    model.symbol_table = std::move(result.symbol_table);
    model.main_symbol = &model.symbol_table.lookup_ref(top);
    for (auto& p : batch.properties) if (p.is_assumption()) report(model, batch, p);
    for (auto& p : batch.properties) if (!p.is_assumption() && !p.is_disabled()) report(model, batch, p);
}

exprt::operandst conjuncts(const exprt& expr) {
    if (expr.id() != ID_and) return {expr};
    exprt::operandst result;
    for (const auto& op : expr.operands())
        for (auto& conjunct : conjuncts(op)) result.push_back(std::move(conjunct));
    return result;
}

// The trace of a refuted AIGER property, in the witness file that EBMC wrote for it. Empty if there is none.
template <typename Literal>
Trace read_witness(const transition_systemt& system, const netlistt& netlist, const std::string& file, const Literal& literal) {
    Trace trace;
    std::ifstream in(file);
    std::string line;
    if (!system.hwmcc_order || system.hwmcc_order->btor2 || !std::getline(in, line) || !std::getline(in, line)) return trace;
    const auto read = [&](const std::vector<irep_idt>& names, std::map<unsigned, bool>& cycle) {
        for (std::size_t i = 0; i < names.size() && i < line.size(); ++i)
            if (const auto found = netlist.var_map.map.find(names[i]); found != netlist.var_map.map.end() && line[i] != 'x')
                cycle[literal(found->second.bits.at(0).current)] = line[i] == '1';
    };
    std::map<unsigned, bool> start;
    if (std::getline(in, line)) read(system.hwmcc_order->states, start);
    while (std::getline(in, line) && line != ".") {
        trace.push_back(std::exchange(start, {}));
        read(system.hwmcc_order->inputs, trace.back());
    }
    return trace;
}

// certify on: the values in a counterexample up to its bad state, one line for each: cycle, name, bits from the lowest.
// A certificate needs only some of them, so a value that is not a plain number is left out.
void write_violation(const trans_tracet& trace, const fs::path& file) {
    std::ofstream out(file);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    const auto last = trace.get_min_failing_timeframe().value_or(trace.states.size() - 1);
    for (std::size_t t = 0; t <= last; ++t)
        for (const auto& [lhs, rhs, location] : trace.states[t].assignments) {
            if (lhs.id() != ID_symbol) continue;
            std::string bits;
            if (rhs.is_true() || rhs.is_false()) bits = rhs.is_true() ? "1" : "0";
            else if (const auto width = verilog_bits_opt(rhs.type()); const auto value = numeric_cast<mp_integer>(rhs)) {
                if (!width) continue;
                for (mp_integer bit = 0, rest = *value < 0 ? *value + power(2, *width) : *value; bit < *width; ++bit, rest /= 2)
                    bits += rest.is_odd() ? '1' : '0';
            } else continue;
            out << t << ' ' << std::quoted(id2string(to_symbol_expr(lhs).get_identifier())) << ' ' << bits << '\n';
        }
}

template <typename Literal>
Trace read_violation(const netlistt& netlist, const std::string& file, const Literal& literal) {
    Trace trace;
    std::ifstream in(file);
    std::size_t t;
    std::string name, bits;
    while (in >> t >> std::quoted(name) >> bits) {
        trace.resize(std::max(trace.size(), t + 1));
        const auto found = netlist.var_map.map.find(name);
        if (found == netlist.var_map.map.end()) continue;
        for (std::size_t i = 0; i < std::min(bits.size(), found->second.bits.size()); ++i)
            trace[t][literal(found->second.bits[i].current)] = bits[i] == '1';
    }
    return trace;
}

// output_aiger numbers netlist variable v as AIGER variable v + 1.
unsigned aiger_literal(literalt l) { return l.is_constant() ? unsigned(l.is_true()) : 2 * (l.var_no() + 1) + l.sign(); }

// Replace temporal operators by monitors.
void instrument(const front::Task& task, transition_systemt& system, ebmc_propertiest& properties, message_handlert& messages) {
    for (auto& p : properties.properties) {
        if (front::model_task(task) || !needs_buechi(p.normalized_expr)) continue;
        ebmc_propertiest single;
        single.properties.push_back(p);
        instrument_buechi(system, single, true, messages);
        p = single.properties.front();
    }
}

// The net that an equation defines, or a part of it; empty if the conjunct is a general constraint.
irep_idt owner(const exprt& conjunct) {
    if (conjunct.id() != ID_equal) return {};
    const auto* net = &to_equal_expr(conjunct).lhs();
    while (net->id() == ID_typecast || net->id() == ID_extractbit || net->id() == ID_extractbits ||
           net->id() == ID_index || net->id() == ID_member) net = &net->operands().front();
    return net->id() == ID_symbol || net->id() == ID_next_symbol ? net->get(ID_identifier) : irep_idt{};
}

using Nets = std::unordered_set<irep_idt>;

template <typename Visit> void visit_nets(const exprt& expr, const Visit& visit) {
    expr.visit_pre([&](const exprt& node) {
        if (node.id() == ID_symbol || node.id() == ID_next_symbol) visit(node.get(ID_identifier));
    });
}

// Only for a search: keep the equations of the nets that the seeds depend on, and the general constraints about them, such
// as the reset. A net that was cut has no equation, or one of the `drivers'. This leaves conjuncts out, so a proof carries over to
// the design, but a run does not. Returns the nets that are left.
Nets proof_cone(transt& trans, const exprt::operandst& seeds, const std::map<irep_idt, exprt::operandst>& drivers) {
    struct Part {
        exprt* section;
        exprt::operandst conjuncts;
        std::vector<bool> keep;
    };
    std::array<Part, 3> parts{{{&trans.invar(), {}, {}}, {&trans.init(), {}, {}}, {&trans.trans(), {}, {}}}};
    std::unordered_map<irep_idt, std::vector<std::pair<Part*, std::size_t>>> equations;
    for (auto& part : parts) {
        part.conjuncts = conjuncts(*part.section);
        part.keep.resize(part.conjuncts.size());
        for (std::size_t i = 0; i < part.conjuncts.size(); ++i)
            if (const auto net = owner(part.conjuncts[i]); !net.empty()) equations[net].emplace_back(&part, i);
            else visit_nets(part.conjuncts[i], [&](const irep_idt& read) { equations[read].emplace_back(&part, i); });
    }
    Nets cone;
    std::vector<irep_idt> todo;
    const auto add = [&](const exprt& expr) {
        visit_nets(expr, [&](const irep_idt& net) { if (cone.insert(net).second) todo.push_back(net); });
    };
    for (const auto& seed : seeds) add(seed);
    while (!todo.empty()) {
        const auto net = todo.back();
        todo.pop_back();
        if (const auto driver = drivers.find(net); driver != drivers.end())
            for (const auto& equation : driver->second) add(equation);
        const auto found = equations.find(net);
        if (found == equations.end()) continue;
        for (const auto& [part, i] : found->second)
            if (!part->keep[i]) {
                part->keep[i] = true;
                add(part->conjuncts[i]);
            }
    }
    for (auto& part : parts) {
        exprt::operandst kept;
        for (std::size_t i = 0; i < part.conjuncts.size(); ++i)
            if (part.keep[i]) kept.push_back(std::move(part.conjuncts[i]));
        *part.section = conjunction(kept);
    }
    return cone;
}

// The literal that holds as long as a property does.
unsigned holding(const netlistt& netlist, const Property& p) {
    if (p.is_unsupported() || p.is_failure()) throw std::runtime_error(id2string(p.name) + ": " + p.status_as_string());
    const auto& expr = netlist.properties.at(p.identifier);
    if (!expr || (expr->id() != ID_sva_always && expr->id() != ID_G && expr->id() != ID_AG) ||
        to_unary_expr(*expr).op().id() != ID_literal)
        throw std::runtime_error(id2string(p.name) + " is not a safety property");
    return aiger_literal(to_literal_expr(to_unary_expr(*expr).op()).get_literal());
}

// The circuit that output_aiger writes for one goal, without the outputs, but in the numbers of a binary file. Its ASCII
// file takes most of the time for a large design.
std::shared_ptr<aiger> binary_design(const netlistt& netlist, const ebmc_propertiest& properties, Numbering& numbers) {
    const auto& vars = netlist.var_map;
    // The resets. What they do not say about the first cycle is a constraint, guarded by a latch that is 1 only then.
    std::map<literalt::var_not, unsigned> resets;
    std::set<literalt::var_not> expanded;
    bvt guarded;
    for (bvt open = netlist.initial; !open.empty();) {
        const auto l = open.back();
        open.pop_back();
        if (l.is_true()) continue;
        if (!l.is_constant() && vars.latches.count(l.var_no())) {
            if (resets.emplace(l.var_no(), !l.sign()).first->second != unsigned(!l.sign())) guarded.push_back(l);
        } else if (!l.is_constant() && !l.sign() && netlist.get_node(l).is_and()) {
            if (expanded.insert(l.var_no()).second) open.insert(open.end(), {netlist.get_node(l).a, netlist.get_node(l).b});
        } else guarded.push_back(l);
    }

    numbers.literal.assign(netlist.nodes.size() + 1, Numbering::none);
    numbers.literal[0] = 0;
    unsigned next = 2;
    const auto number = [&](literalt::var_not v) { return numbers.literal.at(v + 1) = std::exchange(next, next + 2); };
    const auto of = [&](literalt l) { return numbers.of(aiger_literal(l)); };
    const auto printable = [](std::string name) {
        for (auto& c : name) if (static_cast<unsigned char>(c) < ' ') c = '_';
        return name.empty() ? "_" : name;
    };
    const auto name = [&](literalt::var_not v) {
        const auto& bit = vars.reverse_map.at(v);
        return printable(id2string(bit.id) + '[' + std::to_string(bit.bit_nr) + ']');
    };
    const auto result = ic3::new_circuit();
    auto* const aig = result.get();
    for (const auto v : vars.inputs) ::aiger_add_input(aig, number(v), name(v).c_str());
    for (const auto v : vars.nondets) ::aiger_add_input(aig, number(v), nullptr);
    for (const auto v : vars.latches) number(v);
    const auto first = guarded.empty() ? 0 : std::exchange(next, next + 2);
    const auto land = [&](unsigned lhs, unsigned a, unsigned b) { ::aiger_add_and(aig, lhs, std::max(a, b), std::min(a, b)); };
    for (literalt::var_not v = 0; v < netlist.nodes.size(); ++v) // in dependency order, or `of' throws
        if (const auto& node = netlist.nodes[v]; node.is_and()) {
            const auto a = of(node.a), b = of(node.b);
            land(number(v), a, b);
        }
    for (const auto v : vars.latches) {
        const auto lit = of(literalt{v, false});
        ::aiger_add_latch(aig, lit, of(vars.get_next(vars.reverse_map.at(v))), name(v).c_str());
        const auto reset = resets.find(v);
        ::aiger_add_reset(aig, lit, reset == resets.end() ? lit : reset->second);
    }
    for (const auto& p : properties.properties) {
        if (p.is_disabled()) continue;
        const auto holds = numbers.of(holding(netlist, p));
        if (p.is_assumption()) ::aiger_add_constraint(aig, holds, printable(id2string(p.identifier)).c_str());
        else ::aiger_add_bad(aig, holds ^ 1, printable(id2string(p.identifier)).c_str());
    }
    for (const auto l : netlist.constraints) if (!l.is_true()) ::aiger_add_constraint(aig, of(l), nullptr);
    for (const auto l : netlist.transition) ::aiger_add_constraint(aig, of(l), nullptr);
    if (first) {
        ::aiger_add_latch(aig, first, 0, nullptr);
        ::aiger_add_reset(aig, first, 1);
    }
    for (const auto l : guarded) {
        const auto violated = std::exchange(next, next + 2);
        land(violated, first, of(l) ^ 1);
        ::aiger_add_constraint(aig, violated ^ 1, nullptr);
    }
    if (result->num_bad != 1) throw std::runtime_error("the goal is not a single bad state");
    return result;
}

// Whether two circuits differ only in the numbers of their variables, and in the outputs, which mean nothing here.
bool same_design(const aiger& a, const aiger& b) {
    std::vector<unsigned> to(std::size_t(a.maxvar) + 1, Numbering::none), from(std::size_t(b.maxvar) + 1, Numbering::none);
    const auto pair = [&](unsigned x, unsigned y) { // the same variables, in both directions
        auto &there = to.at(x >> 1), &back = from.at(y >> 1);
        if (there == Numbering::none && back == Numbering::none) there = y ^ (x & 1), back = x ^ (y & 1);
        return there == (y ^ (x & 1)) && back == (x ^ (y & 1));
    };
    const auto equal = [&](const aiger_symbol* x, unsigned n, const aiger_symbol* y, unsigned m) {
        bool same = n == m;
        for (unsigned i = 0; same && i < n; ++i)
            same = pair(x[i].lit, y[i].lit) && std::string_view(x[i].name ? x[i].name : "") == (y[i].name ? y[i].name : "");
        return same;
    };
    bool same = pair(0, 0) && equal(a.inputs, a.num_inputs, b.inputs, b.num_inputs) &&
                equal(a.latches, a.num_latches, b.latches, b.num_latches) && a.num_ands == b.num_ands;
    for (unsigned i = 0; same && i < a.num_ands; ++i) {
        const auto &x = a.ands[i], &y = b.ands[i];
        const auto known = [&](unsigned lit) { return to.at(lit >> 1) == Numbering::none ? Numbering::none : to[lit >> 1] ^ (lit & 1); };
        same = std::minmax({known(x.rhs0), known(x.rhs1)}) == std::minmax({y.rhs0, y.rhs1}) && pair(x.lhs, y.lhs);
    }
    for (unsigned i = 0; same && i < a.num_latches; ++i) {
        const auto &x = a.latches[i], &y = b.latches[i];
        same = pair(x.next, y.next) && (x.reset > 1 ? y.reset == y.lit : x.reset == y.reset);
    }
    return same && equal(a.bad, a.num_bad, b.bad, b.num_bad) && equal(a.constraints, a.num_constraints, b.constraints, b.num_constraints);
}

// The inputs that only constraints give a meaning.
template <typename Literal> std::set<unsigned> constrained_inputs(const netlistt& netlist, const Literal& literal) {
    std::set<unsigned> defined;
    for (const auto v : netlist.var_map.nondets) defined.insert(literal(literalt{v, false}));
    for (const auto v : netlist.var_map.inputs) // convert::inputN is a bit that EBMC left to a constraint
        if (id2string(netlist.var_map.reverse_map.at(v).id).rfind("convert::input", 0) == 0)
            defined.insert(literal(literalt{v, false}));
    return defined;
}

// certify on, mode pdr: let the IC3 backend try to prove the last property before EBMC does, on the same part of the
// design. The invariant is written to DIR, as that of EBMC. False if there is no proof, whatever the reason: then EBMC
// decides.
bool prove_with_backend(const cmdlinet& cmd, const front::Task& task, const transition_systemt& model,
                        ebmc_propertiest properties, Deadline deadline, const fs::path& dir, message_handlert& messages) {
    if (model.slot_trace || task.four_state.value) return false;
    try {
        auto system = model;
        system.main_symbol = &system.symbol_table.lookup_ref(model.main_symbol->name);
        instrument(task, system, properties, messages);
        instrument_past(system, properties);
        exprt::operandst seeds;
        for (const auto& p : properties.properties) seeds.push_back(p.normalized_expr);
        system.trans_expr = cone_of_influence(system.trans_expr, seeds, {}, {}, true).trans; // for a proof
        finite_arrays(system, properties);
        const auto netlist = make_netlist(system, properties, cmd, messages);
        holding(netlist, properties.properties.back());
        fs::create_directories(dir);
        output_aiger(netlist, properties, (dir / "top.aag").string());
        auto tools = certification_tools();
        const auto now = std::chrono::steady_clock::now();
        tools.deadline = now + (deadline - now) / 4;
        if (find_invariant(*read_top(dir), tools, dir)) return true;
    } catch (...) {} // EBMC reports what is wrong with the property
    fs::remove_all(dir);
    return false;
}

// certify on: EBMC refutes a property of a Verilog design only with a run that goes on forever, but a run in the AIGER file
// ends at its bad state, and the assumptions may stop it there. Let EBMC look for an infinite run, as it does for a
// refutation of its own, with a bad state in one of the first CYCLES cycles if they are more than its budget.
std::optional<trans_tracet> infinite_run(const cmdlinet& cmd, transition_systemt& system, const ebmc_propertiest& batch,
                                         const Property& goal, std::size_t cycles, message_handlert& messages) {
    auto query = single_target(batch, goal);
    for (const auto& p : query.properties) if (p.is_assumption() && !p.is_assumed()) return std::nullopt; // unsupported
    instrument_buechi(system, query, true, messages);
    auto& target = query.properties.back();
    target.refuted();
    target.witness_depth_hint = cycles - 1;
    const bool deep = cycles > witness_lasso_budget(cmd, std::nullopt).value();
    property_checker_resultt result{query};
    certify_property_witnesses(cmd, system, result, deep ? std::optional(cycles - 1) : std::nullopt, messages);
    auto& checked = result.properties.back();
    if (!refuted(checked) || !checked.witness_trace || !certified(*checked.witness_trace)) return std::nullopt;
    return std::move(checked.witness_trace);
}

// certify on: write the design as an AIGER file and let certify.cpp add the evidence for the verdict. All circuits of
// a proof are parts of this one netlist. A cut net that is not a register is an input here, and its driver a
// constraint of its own, which the steps that cut the net leave out.
void certify(const cmdlinet& cmd, const front::Task& task, transition_systemt& system, Verilog& language,
             const Certification& plan, const fs::path& scratch, Reporter reporter, message_handlert& messages) {
    if (system.slot_trace || task.four_state.value)
        throw std::runtime_error("event slots and four-state values have no certificate");
    const auto& steps = plan.steps;
    const auto& goal = task.properties.front().value;
    std::optional<transition_systemt> uncut; // to confirm a run that the search for a certificate finds
    if (!steps.empty() && !plan.export_only) {
        uncut = system;
        uncut->main_symbol = &uncut->symbol_table.lookup_ref(system.main_symbol->name);
    }
    // EBMC walks through the whole design for each call, so all plain names are resolved in one.
    const auto resolve = [&](const std::set<std::string>& patterns) {
        auto trial = system;
        trial.main_symbol = &trial.symbol_table.lookup_ref(system.main_symbol->name);
        std::vector<cutpointt> cuts;
        if (!apply_cuts(trial, task, {patterns.begin(), patterns.end()}, reporter, messages, &cuts))
            throw std::runtime_error("cannot apply the cuts");
        if (plan.export_only)
            for (const auto& cut : cuts)
                if (cut.kind == cutpointt::kindt::STATE)
                    throw std::runtime_error("cannot export a register as a candidate driver");
        return cuts;
    };
    std::map<std::string, std::vector<cutpointt>> cuts; // by pattern
    std::set<std::string> names;
    for (const auto& step : steps)
        for (const auto& pattern : step.cuts)
            if (pattern.find_first_of("*?") == std::string::npos) names.insert(pattern);
            else if (!cuts.count(pattern)) cuts[pattern] = resolve({pattern});
    const auto named = names.empty() ? std::vector<cutpointt>{} : resolve(names);
    for (const auto& cut : named) cuts[cut.name] = {cut};
    for (const auto& cut : named) cuts.try_emplace(cut.name.substr(cut.name.find('.') + 1), 1, cut); // without the top module
    // The connection of a child's input port is its driver, not a constraint on a free input.
    for (const auto& port : system.verilog_bound_input_ports)
        system.symbol_table.get_writeable_ref(port).is_input = false;
    std::map<irep_idt, exprt::operandst> drivers; // of the cut nets
    std::set<std::string> nets;
    for (const auto& [pattern, records] : cuts)
        for (const auto& cut : records)
            if (cut.kind != cutpointt::kindt::STATE && nets.insert(cut.name).second) drivers[cut.identifier];
    const auto before = conjuncts(system.trans_expr.invar());
    if (!nets.empty()) apply_cutpoints(system, {nets.begin(), nets.end()}, {}, messages);
    const auto kept = conjuncts(system.trans_expr.invar());
    auto next = kept.begin();
    for (const auto& conjunct : before) {
        if (next != kept.end() && *next == conjunct) { ++next; continue; }
        if (conjunct.is_true()) continue;
        const auto* net = &to_equal_expr(conjunct).lhs(); // EBMC removes equations of the net or of parts of it
        while (net->id() != ID_symbol) net = &net->operands().front();
        drivers.at(to_symbol_expr(*net).get_identifier()).push_back(conjunct);
    }
    if (task.reset) language.apply_reset(task, system);
    auto properties = ebmc_propertiest::from_command_line(cmd, system, messages);
    std::set<std::string> targets{goal};
    for (const auto& step : steps) targets.insert(step.property);
    properties.properties.remove_if([&](const Property& p) {
        return p.is_exists_path() || (!p.is_assumption() && !targets.count(id2string(p.name)));
    });
    json_arrayt assumptions; // of the design itself, not the drivers added below
    for (const auto& p : properties.properties)
        if (p.is_assumption())
            assumptions.push_back(json_objectt{{"name", json_stringt{p.name}},
                                               {"location", json_stringt{p.location.as_string()}},
                                               {"constraint", json_stringt{p.identifier}}});
    instrument(task, system, properties, messages);
    Nets used;
    if (plan.export_only) {
        // Do not bit-blast what the goal and the assumptions do not depend on. Nothing here reaches a certificate.
        instrument_past(system, properties);
        exprt::operandst seeds;
        for (const auto& p : properties.properties) {
            if (p.is_unsupported() || p.is_failure())
                throw std::runtime_error(id2string(p.name) + ": " + p.status_as_string());
            seeds.push_back(p.normalized_expr);
        }
        used = proof_cone(system.trans_expr, seeds, drivers);
        for (auto net = drivers.begin(); net != drivers.end();) net = used.count(net->first) ? std::next(net) : drivers.erase(net);
    }
    for (const auto& [net, driver] : drivers) {
        Property p;
        p.identifier = p.name = "crisp::driver::" + id2string(net);
        p.normalized_expr = p.original_expr = sva_always_exprt{conjunction(driver)};
        assume(p);
        properties.properties.push_back(std::move(p));
    }
    finite_arrays(system, properties);
    const auto netlist = plan.export_only
        ? make_netlist(system.symbol_table, system.main_symbol->name, system.trans_expr, properties.make_property_map(),
                       cmd, messages, &used)
        : make_netlist(system, properties, cmd, messages);

    std::map<std::string, unsigned> holds; // by property
    for (auto& p : properties.properties) {
        if (p.is_assumption()) continue;
        holds[id2string(p.name)] = holding(netlist, p);
        if (id2string(p.name) != goal) p.disable();
    }
    const fs::path dir = "cert"; // in this worker's own directory
    fs::create_directories(dir);
    // A proof is about a binary file with its own numbers. All literals of the netlist go through this map.
    std::optional<Numbering> numbers;
    std::shared_ptr<aiger> top;
    if (!steps.empty() && !plan.blame && !plan.export_only) {
        top = binary_design(netlist, properties, numbers.emplace());
        write_top(*top, dir);
        for (auto& [name, lit] : holds) lit = numbers->of(lit);
    }
    // CRISP_CHECK_TOP is a hidden switch for tests: compare the binary file with that of EBMC.
    if (!numbers || std::getenv("CRISP_CHECK_TOP")) {
        output_aiger(netlist, properties, (dir / "top.aag").string());
        const auto text = read_top(dir);
        if (!numbers) top = text;
        else if (!fs::remove(dir / "top.aag") || !same_design(*text, *top))
            throw std::runtime_error("top.aig is not the design that EBMC writes");
    }
    if (!plan.export_only) std::ofstream(dir / "assumptions.json") << assumptions << '\n';
    const auto literal = [&](literalt l) { return numbers ? numbers->of(aiger_literal(l)) : aiger_literal(l); };
    std::optional<Trace> run;
    // The run that certifies the refutation, given one that Crisp found; nothing if EBMC does not confirm it.
    const auto confirm = [&](Trace found) -> std::optional<Trace> {
        if (task.reset) language.apply_reset(task, *uncut);
        const auto batch = ebmc_propertiest::from_command_line(cmd, *uncut, messages);
        const auto target = std::find_if(batch.properties.begin(), batch.properties.end(), [&](const Property& p) {
            return !p.is_assumption() && id2string(p.name) == goal;
        });
        if (finite_prefix_eligible(*uncut, *target)) return found; // a model file: the bad state is enough
        const auto trace = infinite_run(cmd, *uncut, batch, *target, found.size(), messages);
        if (!trace) return std::nullopt;
        write_violation(*trace, scratch / "infinite-run");
        return read_violation(netlist, scratch / "infinite-run", literal);
    };
    if (steps.empty()) {
        run = front::model_task(task) ? read_witness(system, netlist, plan.witness, literal)
                                      : read_violation(netlist, plan.witness, literal);
    } else {
        auto defined = constrained_inputs(netlist, literal);
        const auto bits = [&](const irep_idt& net, std::set<unsigned>& to) {
            for (const auto& bit : netlist.var_map.map.at(net).bits) to.insert(literal(bit.current));
        };
        for (const auto& driver : drivers) bits(driver.first, defined);
        if (plan.export_only) {
            write_export(*top, defined, plan.rounds, scratch / "cone.aig");
            return;
        }
        std::vector<StepCircuit> circuits;
        for (std::size_t i = 0; i < steps.size(); ++i) {
            StepCircuit circuit;
            circuit.bad = holds.at(steps[i].property) ^ 1;
            for (const auto use : steps[i].uses) circuit.lemmas.push_back(holds.at(steps[use].property));
            for (const auto use : steps[i].past) circuit.past.push_back(holds.at(steps[use].property));
            for (const auto& pattern : steps[i].cuts)
                for (const auto& cut : cuts.at(pattern))
                    if (cut.kind == cutpointt::kindt::STATE) bits(cut.identifier, circuit.free);
                    else circuit.dropped.insert("crisp::driver::" + id2string(cut.identifier));
            circuits.push_back(std::move(circuit));
        }
        std::vector<Trace> violations;
        for (const auto& step : steps) violations.push_back(read_violation(netlist, step.violation, literal));
        if (plan.blame) write_blame(*top, circuits, violations, plan, confirm, dir, task.thread.value);
        else run = write_proof(*top, circuits, defined, plan, dir, task.thread.value);
        if (run) {
            for (const auto& step : steps) fs::remove_all(dir / step.id);
            if (!(run = confirm(std::move(*run))))
                throw std::runtime_error("EBMC finds no infinite run with the bad state that the search for a proof reached");
        }
    }
    if (run) write_counterexample(*top, dir, messages, *run);
    fs::rename(dir, scratch / "cert");
}

void solve(const front::Task& task, const fs::path& scratch, Reporter reporter, EngineRun operation, Deadline deadline,
           const std::set<std::string>& skip, const ObligationInputs& obligation, Resident* resident,
           typed_frontend_queryt* query = nullptr) {
    std::string shown;
    const bool search = operation == EngineRun::search;
    auto cmd = command_line(task, &shown, operation);
    // Discovery lists assertions. Only a check can need a native verdict
    // for a property that Slang marks unsupported.
    if (operation == EngineRun::discover) cmd.set("show-properties");
    name_checked(cmd, task, obligation);
    if (operation == EngineRun::control) cmd = without_certification(cmd);
    if (operation == EngineRun::trigger) cmd.set("minisat");
    if (task.obligations.empty() && operation != EngineRun::solve_primary && !search && !obligation.cuts.empty())
        throw std::logic_error("cutpoints outside an obligation or local check");
    for (const auto& cut : obligation.cuts)
        shown += " --cutpoint " + (cut.find(' ') == std::string::npos ? cut : "'" + cut + "'");
    // Record that the job started even if a later attempt times out. Only
    // model-dependent events need to wait for refinement.
    Reporter{reporter.fd}.send(0, "ebmc", std::string("EBMC ") + EBMC_VERSION + ": " + shown);
    const bool model_input = front::model_task(task);
    if (!resident) { // a resident session registered them when it opened
        register_language(new_verilog_language);
        if (model_input) {
            register_language(new_aiger_language);
            register_language(new_btor_language);
        }
        format_hooks();
    }
    CertificationNotes messages(cmd, "Crisp");
    messages.set_verbosity(messaget::M_WARNING);
    Verilog language(cmd, messages);
    bool used_slang = false;
    auto* frontend = find_typed_frontend(slang_frontend_arg(task));
    if (!slang_frontend_arg(task).empty()) language.typed_frontend = [&](const auto& args, auto& handler) {
        // An exact inventory needs the selected declarations and the full
        // assumption ledger. Preserve ordinary enumeration for patterns.
        if (operation == EngineRun::discover && frontend && lazy_elaboration(task) && !task.properties.empty() &&
            std::none_of(task.properties.begin(), task.properties.end(), [](const auto& p) {
                return p.value.find_first_of("*?") != std::string::npos;
            })) {
            typed_frontend_queryt selection;
            selection.predicate_only = true;
            for (const auto& p : task.properties) selection.properties.push_back(p.value);
            auto design = frontend->open_lazy(args, handler);
            used_slang = true;
            return std::optional{design->lower(selection, handler, nullptr)};
        }
        auto result = slang_elaborate(args, handler);
        used_slang = result.has_value();
        return result;
    };
    announce_reset(task);
    const auto report_undriven = [&](const auto& undriven) {
        for (const auto& net : undriven)
            reporter.send(0, "undriven", "undriven " + net.name + " at " +
                          id2string(net.location.get_file()) + ':' + id2string(net.location.get_line()));
        if (!undriven.empty() && task.undriven.value == Undriven::error) throw UndrivenError{};
    };
    const auto undriven_overrides = overrides(task);
    // Only veval uses a prepared session and its live solver. The socket
    // worker must solve the copy it cuts below, never session.check().
    const bool prepared = resident && resident->mode == ResidentMode::live;
    auto request = resident ? resident_request(task, cmd) : resident_check_requestt{};
    if (query) {
        request.lowering = query;
        used_slang = true;
    }
    if (!prepared) request.properties.clear(); // select after cuts, like a standalone check
    for (const auto& [module, item] : obligation.inject)
        request.inject.push_back({module, item});
    std::optional<verilog_elaborationt> elaboration;
    std::unique_ptr<typed_frontend_sessiont> snapshot;
    if (!resident && !request.inject.empty()) {
        language.elaboration = &elaboration;
        if (frontend) language.typed_frontend = [&](const auto& args, auto& handler) {
            return frontend->elaborate(args, handler, &snapshot);
        };
    }
    std::optional<resident_modelt> built;
    if (resident) {
        auto result = resident->session->model(request, messages);
        if (auto* error = std::get_if<resident_errort>(&result);
            error && !request.inject.empty() &&
            (error->kind == resident_errort::kindt::BAD_REQUEST || error->kind == resident_errort::kindt::EBMC_ERROR)) {
            reporter.send(0, "injection-error", error->message);
            return;
        }
        built = answer(std::move(result));
    }
    auto system = built ? std::optional{std::move(built->model)}
        : model_input ? ebmc_languagest{cmd, messages}.transition_system()
        : language.transition_system(report_undriven, undriven_overrides);
    if (!system) throw std::runtime_error("EBMC produced no transition system");
    if (query) query->defer_assumptions = system->deferred_assumptions;
    // Inline-only requests must also honor their assumptions with residents off.
    if (!resident && !request.inject.empty()) {
        try {
            if (!elaboration || elaboration->semantics.multi_clock || elaboration->semantics.four_state)
                throw verilog_injection_unsupportedt{"inject needs a single-clock Verilog design"};
            std::vector<verilog_injected_itemt> items;
            for (const auto& item : request.inject) items.push_back({item.module, item.item});
            verilog_instance_ordert order(*elaboration);
            auto added = frontend ? frontend->inject(*elaboration, order, items, snapshot.get(), messages)
                                  : verilog_inject_properties(*elaboration, order, items, messages);
            verilog_inject_monitor(added.monitor, *system);
            for (auto& symbol : added.properties) {
                if (system->symbol_table.add(symbol))
                    throw verilog_injection_unsupportedt{"duplicate property identifier"};
                if (disable_iff_reads_register(*system, symbol.value))
                    throw verilog_injection_unsupportedt{"the disable condition reads a register"};
            }
        } catch (const verilog_injection_unsupportedt& error) {
            reporter.send(0, "injection-error", "unsupported injection: " + error.reason);
            return;
        }
    }
    if (system->slot_trace) {
        // The embedded frontend bypasses EBMC's CLI dispatch. Enforce the
        // same restrictions once Slang has selected the event model.
        cmd.set("slang-multi-clock");
        // Auto selected event slots. Slang disallows native retries for this model.
        cmd.set("allow-constant-oob-read", false);
        check_verilog_semantics_options(cmd);
        if (task.reset) throw std::runtime_error("event slots conflict with [design] reset");
        if (!task.undriven_overrides.empty())
            throw std::runtime_error("event slots conflict with per-signal undriven settings");
        if (task.smart.value != front::ToolUse::off || task.veval.value != front::ToolUse::off ||
            task.haggis.value != front::ToolUse::off)
            throw std::runtime_error("event slots require smart off, veval off and haggis off");
    }
    if (operation == EngineRun::instances) {
        for (const auto& name : module_instances(*system)) {
            const auto dot = name.find('.');
            if (dot == std::string::npos) continue;
            auto relative = std::string_view(name).substr(dot + 1);
            // Escaped leaf instance names keep a terminating space in Slang's
            // hierarchical path; trim it for matching while keeping the full name.
            while (!relative.empty() && relative.back() == ' ') relative.remove_suffix(1);
            if (pattern_matches(obligation.for_each, relative))
                reporter.send(0, "instance", name);
        }
        return;
    }
    if (operation == EngineRun::certify) {
        if (obligation.certification.export_only && !apply_cuts(*system, task, obligation.cuts, reporter, messages))
            throw std::runtime_error("cannot open cutpoints");
        certify(cmd, task, *system, language, obligation.certification, scratch, reporter, messages);
        return;
    }
    if (!apply_cuts(*system, task, obligation.cuts, reporter, messages)) return;
    if (task.reset && !prepared) language.apply_reset(task, *system);
    if (operation == EngineRun::validate_reset) return;
    auto properties = built ? std::move(built->properties) : ebmc_propertiest::from_command_line(cmd, *system, messages);
    properties.properties.remove_if([](const auto& p) { return p.is_exists_path(); });
    // Relaxed Slang can return an unsupported assumption as a property.
    if (!request.inject.empty())
        for (const auto& p : properties.properties)
            if (p.is_assumption() && !p.is_assumed()) {
                reporter.send(0, "injection-error", id2string(p.name) + ": " + p.status_as_string());
                return;
            }
    // What the design itself assumes, before the lemmas are assumptions too.
    if (!task.obligations.empty() || operation == EngineRun::discover) {
        for (const auto& p : properties.properties) {
            if (!p.is_assumption()) continue;
            std::ostringstream record, expression;
            expression << format(p.original_expr);
            record << std::quoted(id2string(p.name)) << std::quoted(p.location.as_string())
                   << std::quoted(sha256(expression.str()));
            reporter.send(0, "assumption", record.str());
        }
        reporter.send(0, "assumptions-complete", used_slang ? "slang" : "native");
    }
    for (const auto& why : obligation.past
             ? assume_history(*system, properties, task.properties.front().value, obligation.assume, *obligation.past, messages)
             : assume_lemmas(properties, obligation.assume)) {
        reporter.send(0, "unsupported", "lemma " + why);
        return;
    }
    if (!task.properties.empty()) select_properties(task, properties);
    for (auto& p : properties.properties)
        if (!p.is_assumption() && skip.count(id2string(p.name))) p.disable();
    // CRISP_DUMP_DIR=<dir> is a hidden switch for gate rows that compare EBMC pins: one file per EBMC run with the
    // options, the frontend asked for, EBMC's warnings (a whole-design fallback names its reason there), every
    // property with its status and lowered expression, and the transition system.
    if (const char* dir = std::getenv("CRISP_DUMP_DIR")) {
        static std::atomic<unsigned> runs{0};
        std::ostringstream out; // written whole at the end, so a failure leaves no partial file
        const auto frontend = slang_frontend_arg(task);
        out << "options: " << shown << "\nfrontend: " << (frontend.empty() ? "native" : frontend) << '\n';
        for (const auto& warning : messages.warnings()) out << "warning: " << warning << '\n';
        // status_as_string() has no text for DISABLED; for the others it includes the failure reason.
        for (const auto& p : properties.properties)
            out << p.name << ": " << (p.is_disabled() ? std::string("DISABLED") : p.status_as_string()) << "\n  "
                << format(p.normalized_expr) << '\n';
        system->output(out);
        const bool forked = resident && !prepared && obligation.query.has_value();
        const auto pid = forked ? getppid() : getpid();
        const auto index = forked ? *obligation.query : query ? 0u : runs++;
        std::ofstream(fs::path(dir) / (std::to_string(pid) + "-" + std::to_string(index) + ".txt")) << out.str();
    }
    // Certification and the vacuity check lower temporal assumptions through
    // Spot in every mode. check_options already requires it for kind and pdr.
    if (task.mode.value != Mode::kind && task.mode.value != Mode::pdr && !on_path("ltl2tgba"))
        for (const auto& p : properties.properties)
            if (p.is_assumption() && !p.is_disabled() && needs_buechi(p.normalized_expr)) {
                reporter.send(0, "configuration", missing_spot_detail(task, id2string(p.name)));
                return;
            }

    // Both immediate and concurrent checks can become sva_always. Match
    // the original typed statements before relying on the lowered names.
    std::set<irep_idt> labeled;
    if (operation == EngineRun::discover) {
        for (const auto& entry : system->symbol_table.symbols) {
            const auto& value = entry.second.value;
            if (value.id() != ID_verilog_module) continue;
            for (auto it = value.depth_begin(); it != value.depth_end(); ++it)
                if (it->id() == ID_verilog_assert_property && !it->get(ID_base_name).empty())
                    labeled.insert(it->get(ID_identifier));
        }
    }
    std::map<irep_idt, std::size_t> ids;
    for (const auto& p : properties.properties) {
        if (p.is_assumption() || p.is_disabled()) continue;
        const auto index = ids.size();
        ids.emplace(p.identifier, index);
        reporter.send(index, "pending", id2string(p.name));
        if (operation == EngineRun::discover &&
            (labeled.count(p.identifier) || p.location.get_bool("labeled_concurrent_assert")))
            reporter.send(index, "haggis-target");
        // A composed proof's review sheet names where each target is written (spec 47 rule 6).
        if (!task.obligations.empty()) reporter.send(index, "location", p.location.as_string());
    }
    reporter.send(0, "announced");
    if (ids.empty() || operation == EngineRun::discover) return;

    const auto publish_vacuity = [&](const irep_idt& id, const std::string& value) {
        reporter.send(ids.at(id), "vacuity", value);
    };
    if (operation == EngineRun::vacuity || operation == EngineRun::trigger) {
        Targets selected;
        for (const auto& entry : ids) selected.insert(entry.first);
        check_antecedents(cmd, *system, properties, selected, task, deadline, messages, publish_vacuity);
        if (resident && messages.failed()) throw std::runtime_error("EBMC reported an error");
        return;
    }
    const auto complete = [&] { reporter.send(0, "primary-complete"); };
    messaget message(messages);
    Targets proved;
    witness_lasso_observert observe_lasso;
    if (operation == EngineRun::solve_with_lasso) {
        observe_lasso = [&](const witness_lasso_viewt& witness) {
            const auto property = ids.find(witness.property.identifier);
            if (property == ids.end()) return;
            const auto index = property->second;
            try {
                write_lasso_json(witness, scratch / (std::to_string(index) + ".witness.json"));
            } catch (const std::exception& error) {
                reporter.send(index, "witness-unavailable", error.what());
            } catch (...) {
                reporter.send(index, "witness-unavailable", "could not read the certification model");
            }
        };
    }
    auto report = [&](const transition_systemt& model, const ebmc_propertiest& batch, Property& p) {
        if (p.is_assumption()) {
            if (!p.is_assumed()) throw std::runtime_error(id2string(p.name) + ": " + p.status_as_string());
            return;
        }
        if (p.is_disabled()) return;
        // The shared bounded search may supply a finite prefix from its
        // original-goal batch. Apply the backend's policy to that exact query
        // before the original result reaches the parent or progress file.
        if (task.mode.value == Mode::bmc && refuted(p) && (!p.witness_trace || !certified(*p.witness_trace))) {
            auto result = property_checker_resultt{single_target(batch, p)};
            certify_property_witnesses(cmd, model, result, task.depth->value, messages, observe_lasso);
            p.copy_results_from(result.properties.back());
        }
        const auto index = ids.at(p.identifier);
        if (operation == EngineRun::control && refuted(p)) {
            reporter.send(index, "refuted", "witness not certified");
            return;
        }
        // Spec 50: a model property EBMC cannot check, such as justice under
        // kind, is reported as unsupported, an unknown verdict.
        if (p.is_failure() || (p.is_unsupported() && !model_input)) {
            reporter.send(index, "error", p.location.as_string() + ": " + p.status_as_string());
        } else if (refuted(p)) {
            if (p.witness_certificate == Property::witness_certificatet::TOTAL_BDD) {
                reporter.send(index, "refuted", "exact BDD verdict (no certified waveform)");
                p.witness_trace = reconstruct_counterexample(cmd, model, batch, p, messages);
                if (!p.witness_trace) return;
            }
            if (search) {
                if (!p.witness_trace || p.witness_trace->states.empty())
                    throw std::runtime_error("EBMC returned no finite counterexample for " + id2string(p.name));
            } else if (!p.witness_trace || !certified(*p.witness_trace))
                throw std::runtime_error("EBMC did not certify the counterexample for " + id2string(p.name));
            const namespacet ns(model.symbol_table);
            std::ofstream wave(scratch / (std::to_string(index) + ".vcd"));
            wave.exceptions(std::ios::badbit | std::ios::failbit);
            if (search) show_trans_trace_vcd(*p.witness_trace, message, ns, wave);
            else write_wave(*p.witness_trace, message, ns, wave);
            wave.close();
            if (task.certify.value && !model_input)
                write_violation(*p.witness_trace, scratch / (std::to_string(index) + ".violation"));
            // Spec 56: the HWMCC witness of a model file, from the front end's
            // own transition system. It is extra evidence, never a condition.
            if (model_input) {
                std::optional<std::string> why;
                try {
                    why = write_hwmcc_witness(model, p, (scratch / (std::to_string(index) + ".cex")).string());
                } catch (...) {
                    why = "write-failed";
                }
                if (why)
                    reporter.send(index, "hwmcc-witness-unavailable", *why);
            }
            reporter.send(index, "refuted");
        } else if (task.mode.value == Mode::bmc && (p.is_proved_with_bound() || p.is_proved())) {
            reporter.send(index, "passed", "bmc depth " + std::to_string(task.depth->value));
            if (operation == EngineRun::solve_primary && has_antecedent(p.original_expr))
                reporter.send(index, "antecedent");
        } else if (p.is_proved()) {
            reporter.send(index, "proved");
            if (operation == EngineRun::solve_primary && has_antecedent(p.original_expr))
                reporter.send(index, "antecedent");
            proved.insert(p.identifier);
        } else {
            std::string reason;
            if (p.is_proved_with_bound()) reason = "no counterexample through depth " + std::to_string(p.bound);
            else if (task.mode.value == Mode::kind && p.is_inconclusive() && messages.reason(p.name) != "out of memory") {
                reason = "k-induction inconclusive at depth " + std::to_string(task.depth->value);
                if (const auto why = messages.reason(p.name)) reason += ": " + *why;
            } else {
                reason = "EBMC: " + p.status_as_string();
                // A refutation whose witness EBMC could not certify.
                if (p.is_inconclusive())
                    if (const auto why = messages.reason(p.name)) reason += ": " + *why;
            }
            reporter.send(index, "unknown", reason);
        }
    };
    if (task.mode.value == Mode::bmc && operation != EngineRun::solve_primary) {
        check_bounded_assertions(cmd, *system, properties, task, messages, report, complete, publish_vacuity,
                                 observe_lasso);
        return;
    }
    if (prepared && operation == EngineRun::solve_primary) {
        check_resident(*resident->session, request, *system, properties, messages, report);
        if (messages.failed()) throw std::runtime_error("EBMC reported an error");
    } else if (task.mode.value == Mode::pdr && (ids.size() > 1 || task.certify.value)) {
        // Keep the per-property PDR verdicts available even if a later primary check times out. With certify on, the
        // invariant of each proof of the IC3 backend is in a directory of its own.
        for (const auto& p : properties.properties) {
            if (p.is_assumption() || p.is_disabled()) continue;
            auto single = single_target(properties, p);
            if (task.certify.value && operation != EngineRun::control) {
                const auto dir = scratch / (std::to_string(ids.at(p.identifier)) + ".ic3");
                if (prove_with_backend(cmd, task, *system, single, deadline, dir / "backend", messages)) {
                    single.properties.back().proved("ic3");
                    report(*system, single, single.properties.back());
                    continue;
                }
            }
            check_assertions(cmd, *system, single, task, messages, report, observe_lasso);
        }
    } else {
        check_assertions(cmd, *system, properties, task, messages, report, observe_lasso);
    }
    complete();
    if (!search && operation != EngineRun::solve_primary && operation != EngineRun::control)
        check_antecedents(cmd, *system, properties, proved, task, deadline, messages, publish_vacuity);
}
} // namespace

std::shared_ptr<Resident> open_resident(const front::Task& task, ResidentMode mode) {
    register_language(new_verilog_language);
    format_hooks();
    auto cmd = command_line(task);
    CertificationNotes messages(cmd, "Crisp");
    messages.set_verbosity(messaget::M_WARNING);
    resident_open_optionst options;
    for (const auto& file : task.files) options.files.push_back(file.value.string());
    for (const auto& dir : task.includes) options.include_paths.push_back(dir.value.string());
    for (const auto& item : task.defines)
        options.defines.push_back(item.value.name + (item.value.value ? "=" + *item.value.value : ""));
    options.top = task.top->value;
    options.undriven = cmd.value_opt("undriven");
    options.systemverilog = true;
    options.allow_constant_oob_read = cmd.isset("allow-constant-oob-read");
    options.lazy_elaboration = mode == ResidentMode::fork_base && lazy_elaboration(task);
    // The undriven nets of a local check are not reported; they only stop an undriven error task.
    if (!options.lazy_elaboration) options.undriven_reporter = [&](const auto& undriven) {
        if (!undriven.empty() && task.undriven.value == Undriven::error) throw UndrivenError{};
    };
    options.undriven_overrides = overrides(task);
    options.live = mode == ResidentMode::live;
    if (options.live && task.reset)
        options.prepare = [&](transition_systemt& system) { Verilog(cmd, messages).apply_reset(task, system); };
    const auto fe = slang_frontend_arg(task);
    if (!fe.empty()) options.slang_clock_mode = clock_mode(task);
    announce_reset(task);
    auto session = answer(resident_sessiont::open(options, messages, fe.empty() ? "ebmc" : fe));
    return std::make_shared<Resident>(Resident{std::move(session), mode});
}

bool run_engine(const front::Task& task, const std::filesystem::path& scratch, Reporter reporter,
                EngineRun operation, Deadline deadline, const std::set<std::string>& skip,
                const ObligationInputs& obligation, Resident* resident) {
    try {
        if (operation == EngineRun::routes) write_routes(task, scratch / "routes.tsv");
        else if (operation == EngineRun::lower)
            for (const auto& landing : lower_for_veval(task, scratch, reporter))
                reporter.send(0, "landing", encode(landing));
        // A veval landing with no resident is already on its per-check path.
        // Opening another session there would report a failed open twice.
        else if ((operation == EngineRun::search || !task.obligations.empty()) &&
                 (operation == EngineRun::search || operation == EngineRun::solve_primary ||
                  operation == EngineRun::trigger || operation == EngineRun::vacuity || operation == EngineRun::control) &&
                 (!resident || resident->mode == ResidentMode::fork_base) && lazy_elaboration(task) &&
                 task.properties.size() == 1 && task.properties.front().value.find_first_of("*?") == std::string::npos) {
            // Forked search and composition use the same query semantics.
            auto cold = resident ? nullptr : open_resident(task, ResidentMode::fork_base);
            typed_frontend_queryt query;
            query.properties.push_back(task.properties.front().value);
            query.properties.insert(query.properties.end(), obligation.assume.begin(), obligation.assume.end());
            if (obligation.past)
                query.properties.insert(query.properties.end(), obligation.past->begin(), obligation.past->end());
            query.cuts = obligation.cuts;
            query.predicate_only = operation == EngineRun::trigger || operation == EngineRun::vacuity;
            // Composition compares a complete ledger of the original assumptions.
            query.defer_assumptions = operation == EngineRun::search &&
                command_line(task, nullptr, operation).isset("coi-lazy-assumptions");
            for (;;) {
                std::string events;
                try {
                    solve(task, scratch, {reporter.fd, &events}, operation, deadline, skip, obligation,
                          resident ? resident : cold.get(), &query);
                    reporter.write_events(events);
                    break;
                } catch (const expand_conet& more) {
                    null_message_handlert quiet;
                    query.refine(more, quiet);
                }
            }
        } else solve(task, scratch, reporter, operation, deadline, skip, obligation, resident);
        return true;
    } catch (const UndrivenError&) {
        return false;
    } catch (const ebmc_errort& error) {
        const auto where = error.location().as_string();
        throw std::runtime_error((where.empty() ? "" : where + ": ") + error.what());
    } catch (const cprover_exception_baset& error) {
        throw std::runtime_error(error.what());
    } catch (const invariant_failedt& error) {
        throw std::runtime_error(error.what());
    } catch (const std::string& error) {
        throw std::runtime_error(error);
    } catch (const char* error) {
        throw std::runtime_error(error);
    }
}

} // namespace crisp::check
