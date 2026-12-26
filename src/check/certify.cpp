#include "certify.hpp"
#include "equal_nets.hpp"
#include "ic3/backend.hpp"
#include "ic3/circuit.hpp"
#include "lrat.hpp"
#include "sha256.hpp"

#include <solvers/sat/satcheck.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <exception>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <thread>
#include <utility>

#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

extern char** environ;

namespace crisp::check {
namespace {
namespace fs = std::filesystem;
using Lits = std::vector<unsigned>;
using Clock = std::chrono::steady_clock;
using ic3::Builder;
using ic3::Stop;

// Run a program with its output in `log'; returns its exit status, or -1 if it was stopped. It ends with this worker's
// process group.
int call(std::vector<std::string> args, const fs::path& log, const Stop& stop = {}) {
    std::vector<char*> argv;
    for (auto& arg : args) argv.push_back(arg.data());
    argv.push_back(nullptr);
    posix_spawn_file_actions_t files;
    ::posix_spawn_file_actions_init(&files);
    ::posix_spawn_file_actions_addopen(&files, 1, log.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0666);
    ::posix_spawn_file_actions_adddup2(&files, 1, 2);
    pid_t pid;
    const int error = ::posix_spawnp(&pid, argv[0], &files, nullptr, argv.data(), environ);
    ::posix_spawn_file_actions_destroy(&files);
    if (error) throw std::runtime_error("cannot run " + args[0]);
    int status;
    for (pid_t ended; (ended = ::waitpid(pid, &status, stop ? WNOHANG : 0)) != pid;) {
        if (ended < 0 && errno != EINTR) throw std::runtime_error("cannot wait for " + args[0]);
        if (ended == 0 && stop()) ::kill(pid, SIGKILL);
        if (ended == 0) std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

std::string read_file(const fs::path& path) {
    std::ifstream in(path, std::ios::binary);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

template <typename Work> void parallel(std::size_t count, std::size_t threads, const Work& work) {
    std::atomic<std::size_t> next{0};
    std::exception_ptr failed;
    std::mutex mutex;
    const auto worker = [&] {
        for (std::size_t n; (n = next++) < count;)
            try {
                work(n);
            } catch (...) {
                std::lock_guard<std::mutex> lock(mutex);
                if (!failed) failed = std::current_exception();
                next = count;
            }
    };
    std::vector<std::thread> pool;
    try {
        while (pool.size() + 1 < std::min(count, threads)) pool.emplace_back(worker);
    } catch (const std::exception&) {} // the system has no more threads: this one and those that started do the work
    worker();
    for (auto& thread : pool) thread.join();
    if (failed) std::rethrow_exception(failed);
}

// The constraints of a design, and for each the variables that make a step need it: those that only constraints
// define, or if it reads none, everything it reads. Without this, the reset would tie all constraints together.
struct Constraint {
    unsigned lit;
    std::string name;
    Lits keys, reads; // reads: everything
};
std::vector<Constraint> read_constraints(aiger& top, const std::set<unsigned>& defined) {
    std::vector<Constraint> result(top.num_constraints);
    std::vector<unsigned> visited(std::size_t(top.maxvar) + 1); // by variable: 1 + the last constraint that reads it
    std::vector<char> only(visited.size());
    for (const auto lit : defined) if (!(lit & 1)) only[lit >> 1] = true;
    Lits stack;
    for (unsigned i = 0; i < top.num_constraints; ++i) {
        auto& [lit, name, keys, reads] = result[i];
        lit = top.constraints[i].lit;
        if (top.constraints[i].name) name = top.constraints[i].name;
        for (stack = {lit}; !stack.empty();) {
            const auto next = stack.back() & ~1u;
            stack.pop_back();
            if (next == 0 || std::exchange(visited[next >> 1], i + 1) == i + 1) continue;
            if (const auto* gate = ::aiger_is_and(&top, next)) stack.insert(stack.end(), {gate->rhs0, gate->rhs1});
            else {
                reads.push_back(next);
                if (only[next >> 1]) keys.push_back(next);
            }
        }
        if (keys.empty()) keys = reads;
    }
    return result;
}

// The circuit of one step in its file. Its literals differ from those of the design: `latches' and `inputs' are the
// design's literals of its registers and inputs, in the order of the file.
struct Written {
    Lits latches, inputs;
    Lits now;    // the constraints that hold in the current cycle, too, by index
    Lits strict; // the others
    std::vector<const Constraint*> constraints; // those of the design among them
    bool complete = false; // no other constraint has anything to do with the step
};

// What IC3 found for a step before, as gates on top of those of the design.
struct Invariant {
    std::vector<aiger_and> gates;
    unsigned holds = 1;
    std::size_t clauses = 0;
};

// Read the certificate that EBMC or find_invariant wrote to DIR. It is about another netlist of the same design, so its
// latches and inputs are found by name. A part of the invariant that reads anything else is left out.
Invariant read_invariant(const aiger& top, const fs::path& dir) {
    const auto read = [&](const char* file) { return ic3::read_circuit(dir / file); };
    // Either a circuit whose inputs are the latches of the model and whose outputs all hold, or a copy of the model whose
    // bad state is one of the property or a violation of the invariant.
    const bool states = fs::exists(dir / "inv.aig");
    const auto from = read(states ? "inv.aig" : "strengthened.aig");
    const auto model = !states ? from : read(fs::exists(dir / "red.aig") ? "red.aig" : "model.aig");

    constexpr unsigned none = ~0u;
    std::map<std::string, unsigned> named{{"crisp::past[0]", 1}}; // see assume_history: true until a violation
    const auto name = [&](const aiger_symbol& symbol) {
        // The number of an input that EBMC left to a constraint depends on the netlist.
        if (symbol.name && std::string_view(symbol.name).rfind("convert::input", 0) != 0) named.emplace(symbol.name, symbol.lit);
    };
    for (unsigned i = 0; i < top.num_latches; ++i) name(top.latches[i]);
    for (unsigned i = 0; i < top.num_inputs; ++i) name(top.inputs[i]);
    // In a circular proof, assume_history gives the monitors of the design's properties another name.
    const std::string history = "crisp::past::";
    std::set<std::string> renamed;
    for (unsigned i = 0; i < model->num_latches; ++i)
        if (const std::string own = model->latches[i].name ? model->latches[i].name : ""; own.rfind(history, 0) == 0)
            renamed.insert(own.substr(history.size()));
    Lits value(from->maxvar + 1, none);
    value[0] = 0;
    const auto place = [&](unsigned lit, const aiger_symbol& symbol) {
        const std::string own = symbol.name ? symbol.name : "";
        const auto found = named.find(own.rfind(history, 0) == 0 ? own.substr(history.size()) : own);
        if (found != named.end() && !renamed.count(own)) value[lit >> 1] = found->second;
        // EBMC adds a monitor to a property that needs none. It does not leave its first state before a violation.
        else if (own.find("::buechi_state[") != own.npos && symbol.reset <= 1) value[lit >> 1] = symbol.reset;
    };
    for (unsigned i = 0; i < from->num_inputs; ++i)
        if (!states) place(from->inputs[i].lit, from->inputs[i]);
        else if (i < model->num_latches) place(from->inputs[i].lit, model->latches[i]);
    for (unsigned i = 0; i < from->num_latches; ++i) place(from->latches[i].lit, from->latches[i]);

    Invariant result;
    std::map<std::pair<unsigned, unsigned>, unsigned> gates; // by inputs
    for (unsigned i = 0; i < top.num_ands; ++i)
        gates.emplace(std::minmax(top.ands[i].rhs0, top.ands[i].rhs1), top.ands[i].lhs);
    const auto land = [&](unsigned a, unsigned b) {
        if (a == 0 || b == 0) return 0u;
        if (a == none || b == none) return none;
        if (a == 1 || b == 1) return a == 1 ? b : a;
        const unsigned next = 2 * (top.maxvar + 1 + result.gates.size());
        const auto [found, added] = gates.emplace(std::minmax(a, b), next);
        if (added) result.gates.push_back({next, a, b});
        return found->second;
    };
    const auto of = [&](unsigned lit) { return value[lit >> 1] == none ? none : value[lit >> 1] ^ (lit & 1); };
    for (unsigned i = 0; i < from->num_ands; ++i) // in dependency order
        value[from->ands[i].lhs >> 1] = land(of(from->ands[i].rhs0), of(from->ands[i].rhs1));
    std::set<unsigned> seen;
    Lits stack;
    if (states) for (unsigned i = 0; i < from->num_outputs; ++i) stack.push_back(from->outputs[i].lit);
    else stack.push_back(from->bad[0].lit ^ 1);
    while (!stack.empty()) {
        const auto lit = stack.back();
        stack.pop_back();
        if (!seen.insert(lit).second) continue;
        if (const auto* gate = lit & 1 ? nullptr : ::aiger_is_and(from.get(), lit))
            stack.insert(stack.end(), {gate->rhs0, gate->rhs1});
        else if (const auto holds = of(lit); holds != none) {
            result.holds = land(result.holds, holds);
            ++result.clauses;
        }
    }
    return result;
}

constexpr std::size_t all_constraints = ~std::size_t{0}; // also those that have nothing to do with the step
constexpr std::size_t related_constraints = all_constraints - 1; // all that share anything with the step
constexpr std::size_t large_invariant = 5000; // clauses
constexpr const char *ascii_top = "top.aag", *binary_top = "top.aig"; // the design, see write_top

// Write the part of the design that a step reads, with the constraints that share a key with it, then those that share
// one with these, and so on for this many rounds. Leaving a constraint out only makes the step harder to prove. With an
// invariant, a violation of it is a bad state, too. An export has all named constraints that are connected to it: only
// those without a name count as rounds.
Written write_circuit(aiger& top, const StepCircuit& step, const std::vector<Constraint>& constraints, std::size_t rounds,
                      const fs::path& path, const Invariant* invariant = nullptr, bool exporting = false) {
    Written result;
    const auto circuit = ic3::new_circuit();
    std::vector<char> seen(std::size_t(top.maxvar) + 1); // by variable
    seen[0] = true;
    const auto add = [&](unsigned root) {
        for (Lits stack{root}; !stack.empty();) {
            const auto lit = stack.back() & ~1u;
            stack.pop_back();
            if (std::exchange(seen[lit >> 1], true)) continue;
            if (const auto* gate = ::aiger_is_and(&top, lit)) {
                ::aiger_add_and(circuit.get(), lit, gate->rhs0, gate->rhs1);
                stack.insert(stack.end(), {gate->rhs0, gate->rhs1});
            } else if (const auto* latch = ::aiger_is_latch(&top, lit); latch && !step.free.count(lit)) {
                ::aiger_add_latch(circuit.get(), lit, latch->next, latch->name);
                ::aiger_add_reset(circuit.get(), lit, latch->reset);
                result.latches.push_back(lit);
                stack.push_back(latch->next);
            } else {
                const auto* input = ::aiger_is_input(&top, lit);
                ::aiger_add_input(circuit.get(), lit, input ? input->name : nullptr);
                result.inputs.push_back(lit);
            }
        }
    };
    const auto constrain = [&](unsigned lit, Lits& kind, const char* name = nullptr) {
        kind.push_back(circuit->num_constraints);
        ::aiger_add_constraint(circuit.get(), lit, name);
        add(lit);
    };
    add(step.bad);
    unsigned bad = step.bad;
    if (invariant) {
        auto gates = invariant->gates;
        bad = 2 * (top.maxvar + 1 + gates.size()) + 1;
        gates.push_back({bad ^ 1, step.bad ^ 1, invariant->holds});
        for (const auto& gate : gates) {
            ::aiger_add_and(circuit.get(), gate.lhs, gate.rhs0, gate.rhs1);
            for (const auto lit : {gate.rhs0, gate.rhs1}) if (lit >> 1 <= top.maxvar) add(lit);
        }
    }
    ::aiger_add_bad(circuit.get(), bad, exporting ? top.bad[0].name : nullptr);
    for (const auto lemma : step.lemmas) constrain(lemma, result.now);
    for (const auto lemma : step.past) constrain(lemma, result.strict);
    std::vector<const Constraint*> open;
    for (const auto& constraint : constraints)
        if (!step.dropped.count(constraint.name)) open.push_back(&constraint);
    for (std::size_t round = 0;; ++round) {
        const auto rest = std::partition(open.begin(), open.end(), [&](const Constraint* constraint) {
            const bool assumption = exporting && !constraint->name.empty() && constraint->name.rfind("crisp::driver::", 0) != 0;
            if (exporting && constraint->lit == 0) return true;
            if (exporting && constraint->name.empty() && round >= rounds) return false;
            const auto& keys = rounds < related_constraints && !assumption ? constraint->keys : constraint->reads;
            return rounds == all_constraints || std::any_of(keys.begin(), keys.end(), [&](unsigned key) { return seen[key >> 1] != 0; });
        });
        result.complete = rest == open.begin();
        if (result.complete || (round == rounds && !exporting)) break;
        for (auto constraint = open.begin(); constraint != rest; ++constraint) {
            const auto& name = (*constraint)->name;
            constrain((*constraint)->lit, result.now, exporting && !name.empty() ? name.c_str() : nullptr);
            result.constraints.push_back(*constraint);
        }
        open.erase(open.begin(), rest);
    }
    ic3::write_circuit(*circuit, path);
    return result;
}

// The cone of influence of all steps in the design, as a circuit of its own. An exact one has all constraints.
struct Cone {
    std::shared_ptr<aiger> circuit;
    Lits literal; // by variable of the design: 0 outside the cone, else 1 + its literal in the circuit

    unsigned of(unsigned lit) const { return (literal[lit >> 1] - 1) ^ (lit & 1); }
    Lits of(Lits lits) const {
        for (auto& lit : lits) lit = of(lit);
        return lits;
    }
};
Cone cone(aiger& top, const std::vector<StepCircuit>& steps, const std::vector<Written>& written,
          const std::vector<Constraint>& constraints, bool exact) {
    Cone result{ic3::new_circuit(), Lits(top.maxvar + 1)};
    auto& [circuit, literal] = result;
    literal[0] = 1;
    const auto mark = [&](unsigned root) {
        for (Lits stack{root}; !stack.empty();) {
            const auto lit = stack.back() & ~1u;
            stack.pop_back();
            if (std::exchange(literal[lit >> 1], 1)) continue;
            if (const auto* gate = ::aiger_is_and(&top, lit)) stack.insert(stack.end(), {gate->rhs0, gate->rhs1});
            else if (const auto* latch = ::aiger_is_latch(&top, lit)) stack.push_back(latch->next);
        }
    };
    mark(top.bad[0].lit);
    std::set<const Constraint*> kept;
    for (std::size_t i = 0; i < steps.size(); ++i) {
        mark(steps[i].bad);
        for (const auto* lemmas : {&steps[i].lemmas, &steps[i].past}) for (const auto lemma : *lemmas) mark(lemma);
        for (const auto* lits : {&written[i].latches, &written[i].inputs}) for (const auto lit : *lits) mark(lit);
        for (const auto* constraint : written[i].constraints) if (kept.insert(constraint).second) mark(constraint->lit);
    }
    if (exact) for (const auto& constraint : constraints) if (kept.insert(&constraint).second) mark(constraint.lit);
    // Number the variables as a binary file does. The gates are in dependency order.
    unsigned next = 2;
    const auto number = [&](unsigned lit) {
        if (!literal[lit >> 1]) return false;
        literal[lit >> 1] = 1 + std::exchange(next, next + 2);
        return true;
    };
    const auto of = [&](unsigned lit) { return result.of(lit); };
    for (unsigned i = 0; i < top.num_inputs; ++i)
        if (const auto& input = top.inputs[i]; number(input.lit)) ::aiger_add_input(circuit.get(), of(input.lit), input.name);
    for (unsigned i = 0; i < top.num_latches; ++i) number(top.latches[i].lit);
    for (unsigned i = 0; i < top.num_ands; ++i)
        if (const auto& gate = top.ands[i]; number(gate.lhs)) {
            const auto [low, high] = std::minmax({of(gate.rhs0), of(gate.rhs1)});
            ::aiger_add_and(circuit.get(), of(gate.lhs), high, low);
        }
    for (unsigned i = 0; i < top.num_latches; ++i) {
        const auto& latch = top.latches[i];
        if (!literal[latch.lit >> 1]) continue;
        ::aiger_add_latch(circuit.get(), of(latch.lit), of(latch.next), latch.name);
        ::aiger_add_reset(circuit.get(), of(latch.lit), latch.reset > 1 ? of(latch.lit) : latch.reset);
    }
    ::aiger_add_bad(circuit.get(), of(top.bad[0].lit), nullptr);
    for (const auto* constraint : kept) ::aiger_add_constraint(circuit.get(), of(constraint->lit), constraint->name.c_str());
    return result;
}

// Write the cone to DIR/red.aig, and where its parts come from to DIR/coi.map.
void write_cone(const Cone& cone, const aiger& top, const fs::path& dir) {
    ic3::write_circuit(*cone.circuit, dir / "red.aig");
    std::ofstream map(dir / "coi.map");
    map.exceptions(std::ios::badbit | std::ios::failbit);
    const auto places = [&](const char* kind, const aiger_symbol* symbols, unsigned count) {
        map << kind;
        for (unsigned i = 0; i < count; ++i) if (cone.literal[symbols[i].lit >> 1]) map << ' ' << i;
        map << '\n';
    };
    places("latches", top.latches, top.num_latches);
    places("inputs", top.inputs, top.num_inputs);
    map << "nodes";
    for (const auto literal : cone.literal) map << ' ' << literal;
    map << '\n';
}

// The problem of a step as a circuit whose constraints hold in every cycle, for a backend. The latch `violated' records that
// one of the constraints in `strict' did not hold in an earlier cycle. Nets that are equal to an earlier one are left out.
struct Plain {
    std::shared_ptr<aiger> circuit;
    std::vector<std::optional<std::size_t>> latches; // where each one is in the step
};
Plain plain(const std::shared_ptr<aiger>& step, const Lits& strict, const Lits& equal) {
    Plain result{step, {}};
    if (strict.empty() && equal.empty()) {
        for (unsigned i = 0; i < step->num_latches; ++i) result.latches.push_back(i);
        return result;
    }
    const auto& from = *step;
    const auto circuit = result.circuit = ic3::new_circuit();
    circuit->maxvar = from.maxvar;
    const Builder to{circuit.get()};
    Lits value(from.maxvar + 1), past;
    const auto of = [&](unsigned lit) { return value[lit >> 1] ^ (lit & 1); };
    const auto merged = [&](unsigned lit) {
        if (equal.empty() || equal[lit >> 1] == lit) return false;
        value[lit >> 1] = of(equal[lit >> 1]);
        return true;
    };
    for (unsigned i = 0; i < from.num_inputs; ++i) {
        const auto lit = from.inputs[i].lit;
        ::aiger_add_input(circuit.get(), lit, nullptr);
        if (!merged(lit)) value[lit >> 1] = lit;
    }
    for (unsigned i = 0; i < from.num_latches; ++i)
        if (const auto lit = from.latches[i].lit; !merged(lit)) {
            value[lit >> 1] = lit;
            result.latches.push_back(i);
        }
    for (unsigned i = 0; i < from.num_ands; ++i)
        if (const auto& gate = from.ands[i]; !merged(gate.lhs)) value[gate.lhs >> 1] = to.land(of(gate.rhs0), of(gate.rhs1));
    for (const auto& i : result.latches) {
        const auto& latch = from.latches[*i];
        ::aiger_add_latch(circuit.get(), latch.lit, of(latch.next), nullptr);
        ::aiger_add_reset(circuit.get(), latch.lit, latch.reset);
    }
    for (unsigned i = 0; i < from.num_constraints; ++i)
        if (const auto lit = of(from.constraints[i].lit); std::find(strict.begin(), strict.end(), i) != strict.end()) past.push_back(lit);
        else ::aiger_add_constraint(circuit.get(), lit, nullptr);
    ::aiger_add_bad(circuit.get(), of(from.bad[0].lit), nullptr);
    if (!past.empty()) {
        const auto legal = to.all(past), violated = to.fresh();
        ::aiger_add_latch(circuit.get(), violated, 1, nullptr); // its next state needs its literal
        circuit->latches[circuit->num_latches - 1].next = to.lor(violated, legal ^ 1);
        ::aiger_add_constraint(circuit.get(), violated ^ 1, nullptr);
        result.latches.emplace_back();
    }
    return result;
}

// What a search found: a run to the bad state, or a certificate of a proof about `model'.
struct Found {
    std::optional<Trace> run;
    std::shared_ptr<aiger> certificate;
    Plain model;
    Lits equal; // the proof also needs these nets to be equal, see equal_nets
};

// Run one backend on the circuit of a step. Nets that are equal to an earlier one are left out. `why' gets the reason if it
// finds nothing.
std::optional<Found> run_backend(const ic3::Backend& backend, const std::shared_ptr<aiger>& circuit, const Written& step,
                                 Lits equal, const fs::path& scratch, const Stop& stop, std::string& why) {
    auto model = plain(circuit, step.strict, equal);
    const auto answer = backend.search(*model.circuit, scratch, stop);
    if (const auto* safe = std::get_if<ic3::Safe>(&answer))
        return Found{std::nullopt, safe->certificate, std::move(model), std::move(equal)};
    if (const auto* unknown = std::get_if<ic3::Unknown>(&answer)) {
        why = unknown->reason;
        return std::nullopt;
    }
    const auto* unsafe = std::get_if<ic3::Unsafe>(&answer);
    // The values that are not fixed by others: write_run finds the rest.
    Trace trace(unsafe->inputs.size());
    for (std::size_t t = 0; t < trace.size(); ++t)
        for (std::size_t i = 0; i < step.inputs.size(); ++i) trace[t][step.inputs[i]] = unsafe->inputs[t].at(i);
    for (std::size_t i = 0; i < model.latches.size() && !trace.empty(); ++i)
        if (const auto k = model.latches[i]; k && circuit->latches[*k].reset > 1) trace[0][step.latches[*k]] = unsafe->state.at(i);
    return Found{std::move(trace), nullptr, {}, {}};
}

// Make a certificate one of the step in DIR. Returns the witness of its obligation: DIR/inv.aig, an inductive invariant as a
// circuit whose input k is latch k and whose outputs all hold, or 1-induction for a stronger property in DIR/circuit.aig.
std::string adopt(const Found& found, const fs::path& dir, bool strengthen) {
    const auto circuit = ic3::read_circuit(dir / "circuit.aig");
    const auto invariant = ic3::new_circuit();
    const bool alone = !strengthen && ic3::is_invariant(*found.certificate);
    const Builder to{alone ? invariant.get() : circuit.get()};
    Lits own, latches, inputs;
    for (unsigned i = 0; i < circuit->num_latches; ++i) own.push_back(alone ? to.input() : circuit->latches[i].lit);
    for (unsigned i = 0; i < circuit->num_inputs; ++i) inputs.push_back(circuit->inputs[i].lit);
    for (const auto& k : found.model.latches) latches.push_back(k ? own[*k] : 0); // `violated' is false in a run
    const auto holds = ic3::add_invariant(to, *found.model.circuit, *found.certificate, latches, inputs);
    if (alone) {
        for (const auto lit : holds) ::aiger_add_output(invariant.get(), lit, nullptr);
        ic3::write_circuit(*invariant, dir / "inv.aig");
        return '"' + dir.filename().string() + "/inv.aig\"";
    }
    auto& bad = circuit->bad[0].lit;
    bad = to.land(bad ^ 1, to.all(holds)) ^ 1;
    ic3::write_circuit(*circuit, dir / "circuit.aig");
    return "{\"k\": 1}";
}

std::unique_ptr<ic3::Backend> main_backend(const Certification& tools) {
    return tools.builtin ? ic3::builtin() : !tools.external.empty() ? ic3::external(tools.external) : ic3::abc(tools.abc, "pdr");
}

// Several searches for one circuit, at most `threads' at a time; the first that finds something ends the others. If they
// have to take turns, all but the last one are short. `why' gets the reasons of those that failed.
std::optional<Found> search(const Certification& tools, const Written& step, const fs::path& dir, std::size_t threads,
                            std::string& why) {
    struct Engine {
        std::unique_ptr<ic3::Backend> backend;
        bool merge;
        int part; // of the time that is left
    };
    std::vector<Engine> engines;
    const auto add = [&](std::unique_ptr<ic3::Backend> backend, bool merge, int part) {
        engines.push_back({std::move(backend), merge, part});
    };
    const auto circuit = ic3::read_circuit(dir / "circuit.aig");
    if (tools.builtin || !tools.external.empty()) add(main_backend(tools), false, tools.abc.empty() ? 4 : 8);
    if (!tools.abc.empty()) {
        add(ic3::abc(tools.abc, "pdr"), false, 16);
        add(ic3::abc(tools.abc, "bmc3 -g"), false, 16);
        add(ic3::abc(tools.abc, "pdr"), true, 1);
        add(ic3::abc(tools.abc, "pdr -nc"), false, 1);
    } else {
        // A run without the constraints that merging leaves out does not count.
        add(main_backend(tools), true, circuit->num_constraints ? 2 : 1);
        if (threads < engines.size()) add(main_backend(tools), false, 1);
    }
    const bool turns = threads < engines.size();
    std::optional<Found> found;
    std::mutex mutex;
    std::atomic<bool> done{false};
    parallel(engines.size(), threads, [&](std::size_t i) {
        const auto& engine = engines[i];
        const auto now = Clock::now();
        auto limit = turns ? now + (tools.deadline - now) / engine.part : tools.deadline;
        const Stop stop = [&done, &limit] { return done || Clock::now() >= limit; };
        Lits equal;
        if (engine.merge && !stop()) {
            null_message_handlert silent;
            equal = equal_nets(*circuit, step.now, silent, stop);
            if (equal.empty() && !turns) return; // the main search
            if (equal.empty()) limit = tools.deadline; // the main search again, with all of the time
        }
        if (stop()) return;
        const auto own = dir / ("search" + std::to_string(i));
        fs::create_directories(own);
        std::optional<Found> result;
        std::string reason;
        try {
            result = run_backend(*engine.backend, circuit, step, std::move(equal), own, stop, reason);
        } catch (const std::exception& error) {
            reason = error.what();
        }
        // A net that constraints fix may be left out, and the constraint with it: then only proofs count.
        if (engine.merge && circuit->num_constraints && result && result->run) result.reset();
        std::lock_guard<std::mutex> lock(mutex);
        if (why.empty()) why = reason;
        if (result && !done) {
            found = std::move(result);
            done = true;
        }
        fs::remove_all(own);
    });
    return found;
}

// Write FORMULA.lrat, a refutation of FORMULA.cnf. Returns false if the formula is satisfiable.
bool refute(const Certification& tools, const fs::path& formula) {
    const auto proof = fs::path(formula).replace_extension(".lrat");
    // One round of preprocessing first: it shortens the proofs that two copies of a circuit agree.
    const int status = call({tools.cadical, "-q", "--lrat", formula.string(), proof.string(), "-P1"}, "/dev/null",
                            [&] { return Clock::now() >= tools.deadline; });
    if (status == 20) {
        trim(proof);
        return true;
    }
    fs::remove(proof);
    if (status != 10) throw std::runtime_error("CaDiCaL failed on " + formula.string());
    return false;
}

void write_obligations(const Certification& tools, std::vector<std::string> args, const fs::path& dir) {
    args.insert(args.begin(), {tools.vmc_check, "obligations"});
    const auto log = dir / "obligations.log";
    if (call(args, log) != 0) throw std::runtime_error("vmc-check obligations: " + read_file(log));
    fs::remove(log);
}

std::vector<fs::path> formulas(const fs::path& dir) {
    std::vector<fs::path> found;
    for (const auto& entry : fs::recursive_directory_iterator(dir))
        if (entry.path().extension() == ".cnf") found.push_back(entry.path());
    std::sort(found.begin(), found.end());
    return found;
}

std::string list(const Lits& items) {
    std::string text;
    for (const auto item : items) text += (text.empty() ? "" : ", ") + std::to_string(item);
    return "[" + text + "]";
}

// Write the formulas of k-induction for one step to DIR/search.
void write_induction(const Certification& tools, const Written& circuit, std::uint64_t k, const fs::path& dir) {
    const auto search = dir / "search";
    fs::create_directories(search);
    if (circuit.strict.empty()) {
        write_obligations(tools, {"kind", (dir / "circuit.aig").string(), search.string(), std::to_string(k)}, dir);
        return;
    }
    // Only a bundle can say that a constraint does not hold in the current cycle: here, one of the circuit in itself.
    Lits inputs(circuit.inputs.size()), latches(circuit.latches.size());
    for (std::size_t i = 0; i < inputs.size(); ++i) inputs[i] = 2 * (i + 1);
    for (std::size_t i = 0; i < latches.size(); ++i) latches[i] = 2 * (inputs.size() + i + 1);
    const auto manifest = dir / "search.json";
    std::ofstream(manifest) << "{\"format\": \"vmc-bundle-v1\", \"top\": \"circuit.aig\", \"proofs\": \"search/top\", "
                               "\"obligations\": [{\"id\": \"step\", \"hop\": 0, \"circuit\": \"circuit.aig\", "
                               "\"proofs\": \"search\", \"latches\": "
                            << list(latches) << ", \"inputs\": " << list(inputs) << ", \"deps\": [], \"now\": "
                            << list(circuit.now) << ", \"witness\": {\"k\": " << k << "}}]}\n";
    fs::create_directories(search / "top");
    write_obligations(tools, {"compose", manifest.string()}, dir);
    fs::remove(manifest);
}

// The smallest k up to `depth', in powers of two, for which the property is k-inductive, with the proofs; or 0.
std::uint64_t induction(const Certification& tools, std::uint64_t depth, const Written& circuit, const fs::path& dir,
                        std::size_t threads) {
    for (std::uint64_t k = 1;; k = std::min(2 * k, depth)) {
        write_induction(tools, circuit, k, dir);
        const auto search = dir / "search";
        // The step first: it decides whether k is large enough.
        std::atomic<bool> inductive{refute(tools, search / "kstep.cnf")};
        if (inductive)
            parallel(k, threads, [&](std::size_t i) {
                const auto base = search / ("base" + std::to_string(i) + ".cnf");
                if (inductive && fs::exists(base) && !refute(tools, base)) inductive = false;
            });
        if (inductive)
            for (const auto& entry : fs::directory_iterator(search))
                if (entry.path().extension() == ".lrat") fs::rename(entry.path(), dir / entry.path().filename());
        fs::remove_all(search);
        if (inductive) return k;
        if (k >= depth) return 0;
    }
}

// Write the circuit in FROM with a new literal, true if all equal nets are equal: as its property in PROPERTY, and as
// one more constraint in place of FROM.
void write_equal(const fs::path& from, const Lits& equal, const fs::path& property) {
    for (const auto& path : {property, from}) {
        const auto circuit = ic3::read_circuit(from);
        const Builder to{circuit.get()};
        Lits same;
        for (unsigned v = 0; v < equal.size(); ++v)
            if (const unsigned a = 2 * v, b = equal[v]; a != b)
                same.push_back(to.land(to.land(a, b ^ 1) ^ 1, to.land(a ^ 1, b) ^ 1));
        const auto all = to.all(same);
        if (path == from) ::aiger_add_constraint(circuit.get(), all, nullptr);
        else circuit->bad[0].lit = all ^ 1;
        ic3::write_circuit(*circuit, path);
    }
}

// Write FILE, the inputs of a run of AIG to its bad state. In the last cycle, the constraints in `strict', by index, need
// not hold. Returns false if there is none with the values of a `hint' in as many cycles.
bool write_run(const aiger& aig, const fs::path& file, message_handlert& messages, const Trace& hint, const Lits& strict) {
    for (std::size_t frames = std::max<std::size_t>(1, hint.size());; frames *= 2) {
        satcheckt solver(messages);
        // The literal of every AIGER variable in every frame. The gates are in dependency order.
        std::vector<bvt> at;
        bvt bad;
        literalt legal = const_literal(true);
        const auto of = [&](std::size_t t, unsigned lit) { return at[t][lit >> 1] ^ bool(lit & 1); };
        for (std::size_t t = 0; t < frames; ++t) {
            at.emplace_back(aig.maxvar + 1, const_literal(false));
            for (unsigned i = 0; i < aig.num_inputs; ++i) at[t][aig.inputs[i].lit >> 1] = solver.new_variable();
            for (unsigned i = 0; i < aig.num_latches; ++i) {
                const auto& latch = aig.latches[i];
                at[t][latch.lit >> 1] = t ? of(t - 1, latch.next)
                                          : latch.reset > 1 ? solver.new_variable() : const_literal(latch.reset);
            }
            for (unsigned i = 0; i < aig.num_ands; ++i)
                at[t][aig.ands[i].lhs >> 1] = solver.land(of(t, aig.ands[i].rhs0), of(t, aig.ands[i].rhs1));
            literalt now = legal;
            for (unsigned i = 0; i < aig.num_constraints; ++i) {
                const auto constraint = of(t, aig.constraints[i].lit);
                legal = solver.land(legal, constraint);
                if (std::find(strict.begin(), strict.end(), i) == strict.end()) now = solver.land(now, constraint);
            }
            bad.push_back(solver.land(now, of(t, aig.bad[0].lit)));
        }
        for (std::size_t t = 0; t < hint.size(); ++t)
            for (const auto& [lit, high] : hint[t]) solver.l_set_to(of(t, lit), high);
        solver.l_set_to_true(solver.lor(bad));
        if (solver.prop_solve() != propt::resultt::P_SATISFIABLE) {
            if (hint.empty()) continue;
            return false;
        }
        const auto digit = [&](literalt lit) { return solver.l_get(lit).is_true() ? '1' : '0'; };
        std::ofstream out(file);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out << "1\nb0\n";
        for (unsigned i = 0; i < aig.num_latches; ++i) out << digit(of(0, aig.latches[i].lit));
        for (std::size_t t = 0; t == 0 || digit(bad[t - 1]) == '0'; ++t) {
            out << '\n';
            for (unsigned i = 0; i < aig.num_inputs; ++i) out << digit(of(t, aig.inputs[i].lit));
        }
        out << "\n.\n";
        return true;
    }
}

// An obligation of the manifest: a step or its equal nets.
struct Entry {
    std::string id;
    std::size_t hop;
    std::string witness, deps; // deps: besides those of the step
    Lits now;
    Lits guarantee = {}; // for a blame
};

// In the same cycle, a step uses only earlier ones and its own equal nets, so the hops fall along every such use.
std::size_t hop_of(std::size_t step, std::size_t steps) { return 2 * (steps - 1 - step); }

// Write DIR/manifest.json with the hashes of all files in DIR, and before that call `prove' on one without them. The
// modules are placed on the cone, unless it is all of the design. The formulas depend on the cone only, so `prove' gets a
// manifest about it, which spares vmc-check the design. The one that remains is always about the design.
void write_manifest(const aiger& top, const std::vector<ProofStep>& steps, const std::vector<std::vector<Entry>>& entries,
                    const std::vector<Written>& written, const Cone& part, const std::string& lift, const fs::path& dir,
                    const std::function<void(const fs::path& manifest)>& prove) {
    const bool reduced = part.circuit->maxvar < top.maxvar || part.circuit->num_constraints < top.num_constraints;
    if (reduced) write_cone(part, top, dir);
    std::string obligations;
    for (std::size_t i = 0; i < steps.size(); ++i)
        for (auto [id, hop, witness, deps, now, guarantee] : entries[i]) {
            for (const auto& [uses, kind] : {std::pair{&steps[i].uses, "same_cycle"}, {&steps[i].past, "strict_past"}})
                for (const auto use : *uses)
                    deps += (deps.empty() ? "" : ", ") + ("{\"id\": \"" + steps[use].id + "\", \"kind\": \"" + kind + "\"}");
            const auto place = [&](const Lits& lits) { return list(reduced ? part.of(lits) : lits); };
            obligations += (obligations.empty() ? "\n  " : ",\n  ") + ("{\"id\": \"" + id + "\", \"hop\": ") +
                           std::to_string(hop) + ", \"circuit\": \"" + id + "/circuit.aig\", \"proofs\": \"" + id +
                           "\",\n   \"latches\": " + place(written[i].latches) + ",\n   \"inputs\": " +
                           place(written[i].inputs) + ",\n   \"deps\": [" + deps + "], \"now\": " + list(now) +
                           (guarantee.empty() ? "" : ", \"guarantee\": " + place(guarantee)) + ", \"witness\": " + witness + "}";
        }
    const auto manifest = dir / "manifest.json", formulas = dir / "formulas.json";
    const auto write = [&](const fs::path& file, const std::string& circuit, const std::string& hashes) {
        std::ofstream out(file);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out << "{\"format\": \"vmc-bundle-v1\",\n \"top\": \"" << circuit << "\",\n ";
        if (reduced && circuit != "red.aig") out << "\"coi\": {\"circuit\": \"red.aig\", \"map\": \"coi.map\"},\n ";
        out << "\"obligations\": [" << obligations << "]" << lift << hashes << "}\n";
    };
    const auto design = fs::exists(dir / binary_top) ? binary_top : ascii_top;
    write(formulas, reduced ? "red.aig" : design, "");
    prove(formulas);
    fs::remove(formulas);
    std::map<std::string, std::string> hashes;
    for (const auto& entry : fs::recursive_directory_iterator(dir))
        if (entry.is_regular_file())
            hashes[entry.path().lexically_relative(dir).string()] = sha256(read_file(entry.path()));
    std::string text;
    for (const auto& [file, hash] : hashes)
        text += (text.empty() ? "" : ",\n  ") + ("\"" + file + "\": \"" + hash + "\"");
    write(manifest, design, ",\n \"sha256\": {\n  " + text + "}");
}

// A program: the file that VARIABLE names, or else the first of these in PATH. Empty if there is none.
std::string tool(const char* variable, std::initializer_list<const char*> programs) {
    if (const char* file = std::getenv(variable)) {
        const auto path = fs::absolute(file);
        return ::access(path.c_str(), X_OK) == 0 && fs::is_regular_file(path) ? path.string() : "";
    }
    for (const auto* program : programs) if (auto found = find_on_path(program); !found.empty()) return found;
    return "";
}

} // namespace

Certification certification_tools() {
    Certification tools;
    const auto need = [](const char* variable, std::initializer_list<const char*> programs) {
        auto found = tool(variable, programs);
        if (found.empty())
            throw std::runtime_error(std::string(*programs.begin()) + " not found; set " + variable + " or add its directory to PATH");
        return found;
    };
    tools.vmc_check = need("CRISP_VMC_CHECK", {"vmc-check"});
    tools.cadical = need("CRISP_CADICAL", {"cadical"});
    const char* value = std::getenv("CRISP_IC3_BACKEND");
    const std::string backend = value ? value : "", external = "external:";
    if (backend.empty() || backend == "builtin") {
        tools.builtin = true;
        if (backend.empty()) tools.abc = tool("CRISP_ABC", {"yosys-abc"});
    } else if (backend == "abc") tools.abc = need("CRISP_ABC", {"yosys-abc"});
    else if (backend == "ric3") tools.external = {need("CRISP_RIC3", {"rIC3", "ric3"}), "-e", "ic3", "{model}", "{certificate}"};
    else if (backend.rfind(external, 0) == 0) {
        std::istringstream words(backend.substr(external.size()));
        for (std::string word; words >> word;) tools.external.push_back(word);
        for (const auto* file : {"{model}", "{certificate}"})
            if (backend.find(file) == backend.npos) throw std::runtime_error("the command in CRISP_IC3_BACKEND needs " + std::string(file));
        // The worker has a directory of its own.
        auto& program = tools.external.front();
        if (program.find('/') != program.npos) program = fs::absolute(program).string();
        else program = find_on_path(program);
        if (::access(program.c_str(), X_OK) != 0) throw std::runtime_error("cannot run the command in CRISP_IC3_BACKEND");
    } else throw std::runtime_error("CRISP_IC3_BACKEND is " + backend + ", not builtin, abc, ric3 or external:COMMAND");
    return tools;
}

std::shared_ptr<aiger> read_top(const fs::path& dir) {
    auto top = ic3::read_circuit(dir / ascii_top);
    if (top->num_bad != 1) throw std::runtime_error("the goal is not a single bad state");
    return top;
}

unsigned Numbering::of(unsigned lit) const {
    if (literal.at(lit >> 1) == none) throw std::runtime_error("the design has no literal " + std::to_string(lit));
    return literal[lit >> 1] ^ (lit & 1);
}

void write_top(aiger& top, const fs::path& dir) {
    if (!::aiger_is_reencoded(&top)) throw std::runtime_error("the design does not have the numbers of a binary file");
    ic3::write_circuit(top, dir / binary_top);
}

void write_export(aiger& top, const std::set<unsigned>& defined, std::size_t rounds, const fs::path& path) {
    StepCircuit step;
    step.bad = top.bad[0].lit;
    write_circuit(top, step, read_constraints(top, defined), rounds, path, nullptr, true);
}

void write_counterexample(aiger& aig, const fs::path& dir, message_handlert& messages, const Trace& hint) {
    if (fs::remove(dir / binary_top)) ic3::write_circuit(aig, dir / ascii_top); // the search for a proof found a run
    if (!write_run(aig, dir / "witness", messages, hint, {}))
        throw std::runtime_error("the counterexample does not hold for " + (dir / "witness").string());
}

std::optional<Trace> write_proof(aiger& top, const std::vector<StepCircuit>& circuits, const std::set<unsigned>& defined,
                                 const Certification& plan, const fs::path& dir, std::size_t threads) {
    const auto& steps = plan.steps;
    std::once_flag read;
    const std::vector<Constraint> none;
    std::vector<Constraint> all; // `written' refers to it
    const auto constraints = [&]() -> const std::vector<Constraint>& {
        std::call_once(read, [&] { all = read_constraints(top, defined); });
        return all;
    };
    std::vector<std::vector<Entry>> entries(steps.size());
    std::vector<Written> written(steps.size());
    std::optional<Trace> refuted; // only a proof of one step without cuts is about the runs of the design
    const auto spare = std::max<std::size_t>(1, threads / steps.size());
    parallel(steps.size(), threads, [&](std::size_t i) {
        const auto& step = steps[i];
        const auto own = dir / step.id;
        const auto hop = hop_of(i, steps.size());
        fs::create_directories(own);
        // Most constraints have nothing to do with the property: add more of them until they suffice. Only the first
        // attempt has none, and does not even read them.
        const auto inductive = [&](std::uint64_t depth, const Invariant* invariant) {
            written[i].complete = false;
            for (std::size_t rounds = 0; !written[i].complete; rounds = rounds ? 2 * rounds : 1) {
                written[i] = write_circuit(top, circuits[i], rounds ? constraints() : none, rounds,
                                           own / "circuit.aig", invariant);
                if (rounds == 0) written[i].complete = top.num_constraints == 0;
                else if (written[i].constraints.empty()) break; // the same circuit again
                if (const auto k = induction(plan, depth, written[i], own, spare)) {
                    entries[i] = {{step.id, hop, "{\"k\": " + std::to_string(k) + "}", "", written[i].now}};
                    return true;
                }
            }
            return false;
        };
        // The invariant of the engine makes the property inductive, but a very large one takes longer than another proof.
        std::optional<Invariant> known;
        if (!step.invariant.empty()) known = read_invariant(top, step.invariant);
        const bool large = known && known->clauses > large_invariant;
        if (known && !large && inductive(1, &*known)) return;
        if (inductive(large ? std::max<std::uint64_t>(step.depth, 4) : step.depth, nullptr)) return;
        std::optional<Found> found;
        std::string why;
        if (large && inductive(1, &*known)) return;
        // A run may exist only because the keys do not connect all constraints that matter.
        for (const auto rounds : {constraints().size(), related_constraints}) {
            auto next = write_circuit(top, circuits[i], constraints(), rounds, own / "circuit.aig");
            if (found && next.constraints.size() == written[i].constraints.size()) break; // nothing was left out
            written[i] = std::move(next);
            found = search(plan, written[i], own, spare, why);
            if (!found || !found->run) break;
        }
        if (!found) throw std::runtime_error("no invariant found for " + step.property + (why.empty() ? "" : ": " + why));
        if (found->run) {
            if (steps.size() > 1 || !step.cuts.empty())
                throw std::runtime_error(step.property + " does not hold in " + step.id);
            refuted = std::move(found->run);
            return;
        }
        Entry entry{step.id, hop, adopt(*found, own, false), "", written[i].now};
        if (!found->equal.empty()) {
            const auto id = step.id + ".equal";
            fs::create_directories(dir / id);
            write_equal(own / "circuit.aig", found->equal, dir / id / "circuit.aig");
            entries[i] = {{id, hop + 1, "{\"k\": 1}", "", written[i].now}};
            entry.now.push_back(written[i].now.size() + written[i].strict.size());
            entry.deps = "{\"id\": \"" + id + "\", \"kind\": \"same_cycle\"}";
        }
        // An invariant has its proofs below. The other form is still 1-inductive only if the backend is right.
        auto last = written[i];
        last.now = entry.now;
        if (!fs::exists(own / "inv.aig") && !induction(plan, 1, last, own, spare))
            throw std::runtime_error("the certificate for " + step.property + " from the IC3 backend is wrong");
        entries[i].push_back(std::move(entry));
    });
    if (refuted) return refuted;

    write_manifest(top, steps, entries, written, cone(top, circuits, written, all, false),
                   ",\n \"lift\": [\"" + steps[plan.goal].id + "\"]", dir, [&](const fs::path& manifest) {
        write_obligations(plan, {"compose", manifest.string()}, dir);
        const auto open = formulas(dir);
        parallel(open.size(), threads, [&](std::size_t i) {
            const auto proof = fs::path(open[i]).replace_extension(".lrat");
            if (!fs::exists(proof) && !prove_by_structure(open[i], proof) && !refute(plan, open[i]))
                throw std::runtime_error("the proof obligation " +
                                         open[i].lexically_relative(dir).replace_extension().string() + " does not hold");
            fs::remove(open[i]);
        });
    });
    return std::nullopt;
}

bool find_invariant(aiger& top, const Certification& tools, const fs::path& dir) {
    const auto scratch = dir / "search";
    fs::create_directories(scratch);
    const auto constraints = read_constraints(top, {});
    const auto written = write_circuit(top, {top.bad[0].lit, {}, {}, {}, {}}, constraints, related_constraints, dir / "circuit.aig");
    std::string why;
    const auto found = run_backend(*main_backend(tools), ic3::read_circuit(dir / "circuit.aig"), written, {}, scratch,
                                   [&] { return Clock::now() >= tools.deadline; }, why);
    fs::remove_all(scratch);
    if (!found || found->run) return false;
    fs::copy_file(dir / "circuit.aig", dir / "plain.aig");
    adopt(*found, dir, true);
    fs::copy_file(dir / "circuit.aig", dir / "strengthened.aig");
    std::ofstream(dir / "manifest.json") << "{}\n"; // as in a certificate of EBMC, see read_invariant
    if (read_invariant(top, dir).clauses <= large_invariant) return induction(tools, 1, written, dir, 1) != 0;
    fs::rename(dir / "plain.aig", dir / "circuit.aig"); // as in write_proof
    return induction(tools, 4, written, dir, 1) != 0;
}

// The design with the environment of one step left open: its bad state is that of the step, and a latch that the step does
// not own is an input. The guarantees that the step uses are constraints, after those of the design.
std::shared_ptr<aiger> open_design(const aiger& host, const Lits& own, const Lits& lemmas, const Lits& past, unsigned bad) {
    const auto circuit = ic3::new_circuit();
    const std::set<unsigned> mine(own.begin(), own.end());
    for (unsigned i = 0; i < host.num_inputs; ++i) ::aiger_add_input(circuit.get(), host.inputs[i].lit, nullptr);
    for (unsigned i = 0; i < host.num_latches; ++i) {
        const auto& latch = host.latches[i];
        if (!mine.count(latch.lit)) {
            ::aiger_add_input(circuit.get(), latch.lit, nullptr);
            continue;
        }
        ::aiger_add_latch(circuit.get(), latch.lit, latch.next, nullptr);
        ::aiger_add_reset(circuit.get(), latch.lit, latch.reset);
    }
    for (unsigned i = 0; i < host.num_ands; ++i)
        ::aiger_add_and(circuit.get(), host.ands[i].lhs, host.ands[i].rhs0, host.ands[i].rhs1);
    for (unsigned i = 0; i < host.num_constraints; ++i) ::aiger_add_constraint(circuit.get(), host.constraints[i].lit, nullptr);
    for (const auto* lits : {&lemmas, &past}) for (const auto lit : *lits) ::aiger_add_constraint(circuit.get(), lit, nullptr);
    ::aiger_add_bad(circuit.get(), bad, nullptr);
    return circuit;
}

void write_blame(aiger& top, const std::vector<StepCircuit>& circuits, const std::vector<Trace>& violations,
                 const Certification& plan, const std::function<std::optional<Trace>(Trace)>& confirm, const fs::path& dir,
                 std::size_t threads) {
    const auto& steps = plan.steps;
    const auto constraints = read_constraints(top, {});
    std::vector<std::vector<Entry>> entries(steps.size());
    std::vector<Written> written(steps.size());
    parallel(steps.size(), threads, [&](std::size_t i) {
        const auto own = dir / steps[i].id;
        fs::create_directories(own);
        // All constraints, or a run that breaks a missing one would blame the module.
        written[i] = write_circuit(top, circuits[i], constraints, all_constraints, own / "circuit.aig");
        entries[i] = {{steps[i].id, hop_of(i, steps.size()), "{\"k\": 1}", "", written[i].now, {circuits[i].bad ^ 1}}};
    });

    // A counterexample carries over from the cone only if it has all constraints.
    const auto part = cone(top, circuits, written, constraints, true);
    write_manifest(top, steps, entries, written, part, "", dir, [&](const fs::path&) {
        // The runs are those of the circuit that the modules are placed on.
        const bool reduced = fs::exists(dir / "red.aig");
        const auto model = reduced ? part.circuit : std::shared_ptr<aiger>(std::shared_ptr<aiger>(), &top);
        const auto& host = *model;
        const auto of = [&](unsigned lit) { return reduced ? part.of(lit) : lit; };
        const auto all_of = [&](const Lits& lits) { return reduced ? part.of(lits) : lits; };
        parallel(steps.size(), threads, [&](std::size_t i) {
            if (steps[i].violation.empty()) return;
            const auto& step = circuits[i];
            const auto design = open_design(host, all_of(written[i].latches), all_of(step.lemmas), all_of(step.past), of(step.bad));
            Lits strict;
            for (auto k = design->num_constraints - step.past.size(); k < design->num_constraints; ++k) strict.push_back(k);
            Trace run(violations[i].size());
            for (std::size_t t = 0; t < run.size(); ++t)
                for (const auto* lits : {&written[i].inputs, &written[i].latches})
                    for (const auto lit : *lits)
                        if (const auto found = violations[i][t].find(lit); found != violations[i][t].end())
                            run[t][of(lit)] = found->second;
            // The engine left the cut nets open. The design may not allow their values, but others, maybe in more cycles.
            const auto file = dir / steps[i].id / "witness";
            null_message_handlert silent;
            if (write_run(*design, file, silent, run, strict)) return;
            for (auto cycles = run.size(); cycles <= std::max<std::size_t>(16, 2 * run.size()); cycles *= 2)
                if (write_run(*design, file, silent, Trace(cycles), strict)) return;
        });
        Written all;
        for (unsigned i = 0; i < host.num_inputs; ++i) all.inputs.push_back(host.inputs[i].lit);
        for (unsigned i = 0; i < host.num_latches; ++i) all.latches.push_back(host.latches[i].lit);
        for (unsigned i = 0; i < host.num_constraints; ++i) all.now.push_back(i);
        const auto now = Clock::now();
        const auto limit = std::min(now + std::chrono::seconds(30), now + (plan.deadline - now) / 4);
        const auto search = dir / "search";
        fs::create_directories(search);
        const auto backend = plan.abc.empty() ? main_backend(plan) : ic3::abc(plan.abc, "bmc3 -g");
        std::string why;
        std::optional<Found> found;
        try {
            found = run_backend(*backend, model, all, {}, search, [&] { return Clock::now() >= limit; }, why);
        } catch (const std::exception&) {} // the certificate says enough without it
        fs::remove_all(search);
        if (!found || !found->run) return;
        const auto confirmed = confirm(std::move(*found->run));
        if (!confirmed) return;
        Trace run(confirmed->size());
        for (std::size_t t = 0; t < run.size(); ++t)
            for (const auto& [lit, high] : (*confirmed)[t])
                if (!reduced || part.literal[lit >> 1]) run[t][of(lit)] = high;
        null_message_handlert silent;
        write_run(host, dir / "witness", silent, run, {});
    });
}
} // namespace crisp::check
