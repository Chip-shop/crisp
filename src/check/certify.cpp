#include "certify.hpp"
#include "equal_nets.hpp"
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

extern "C" {
#include <aiger-1.9/aiger.h>
}

extern char** environ;

namespace crisp::check {
namespace {
namespace fs = std::filesystem;
using Lits = std::vector<unsigned>;
using Clock = std::chrono::steady_clock;
using Stop = std::function<bool()>;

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
    std::vector<std::thread> pool;
    for (std::size_t i = 0; i < std::min(count, std::max<std::size_t>(1, threads)); ++i)
        pool.emplace_back([&] {
            for (std::size_t n; (n = next++) < count;)
                try {
                    work(n);
                } catch (...) {
                    std::lock_guard<std::mutex> lock(mutex);
                    if (!failed) failed = std::current_exception();
                    next = count;
                }
        });
    for (auto& thread : pool) thread.join();
    if (failed) std::rethrow_exception(failed);
}

std::shared_ptr<aiger> new_aiger() { return {::aiger_init(), ::aiger_reset}; }

void write(aiger* aig, const fs::path& path) {
    if (const char* error = ::aiger_check(aig)) throw std::runtime_error(path.string() + ": " + error);
    if (!::aiger_open_and_write_to_file(aig, path.c_str())) throw std::runtime_error("cannot write " + path.string());
}

// Adds gates to a circuit under construction.
struct Builder {
    aiger* aig;
    unsigned fresh() const { return 2 * (aig->maxvar + 1); }
    unsigned input() const {
        const auto lit = fresh();
        ::aiger_add_input(aig, lit, nullptr);
        return lit;
    }
    unsigned land(unsigned a, unsigned b) const {
        if (a == 0 || b == 0) return 0;
        if (a == 1 || b == 1) return a == 1 ? b : a;
        const auto lit = fresh();
        ::aiger_add_and(aig, lit, a, b);
        return lit;
    }
    unsigned lor(unsigned a, unsigned b) const { return land(a ^ 1, b ^ 1) ^ 1; }
    unsigned all(const Lits& lits) const {
        unsigned result = 1;
        for (const auto lit : lits) result = land(result, lit);
        return result;
    }
};

// The constraints of a design, and for each the variables that make a step need it: those that only constraints
// define, or if it reads none, everything it reads. Without this, the reset would tie all constraints together.
struct Constraint {
    unsigned lit;
    std::string name;
    std::set<unsigned> keys;
};
std::vector<Constraint> read_constraints(aiger& top, const std::set<unsigned>& defined) {
    std::vector<Constraint> result;
    for (unsigned i = 0; i < top.num_constraints; ++i) {
        const auto& constraint = top.constraints[i];
        std::set<unsigned> seen{0}, leaves, keys;
        for (Lits stack{constraint.lit}; !stack.empty();) {
            const auto lit = stack.back() & ~1u;
            stack.pop_back();
            if (!seen.insert(lit).second) continue;
            if (const auto* gate = ::aiger_is_and(&top, lit)) stack.insert(stack.end(), {gate->rhs0, gate->rhs1});
            else leaves.insert(lit);
        }
        std::set_intersection(leaves.begin(), leaves.end(), defined.begin(), defined.end(),
                              std::inserter(keys, keys.end()));
        result.push_back({constraint.lit, constraint.name ? constraint.name : "", keys.empty() ? leaves : keys});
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

// What EBMC's new IC3 found for a step, as gates on top of those of the design.
struct Invariant {
    std::vector<aiger_and> gates;
    unsigned holds = 1;
    std::size_t clauses = 0;
};

// Read the certificate that EBMC wrote to DIR. It is about another netlist of the same design, so its latches and inputs
// are found by name. A part of the invariant that reads anything else is left out.
Invariant read_invariant(const aiger& top, const fs::path& dir) {
    const auto read = [&](const char* file) {
        auto circuit = new_aiger();
        if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), (dir / file).c_str()))
            throw std::runtime_error((dir / file).string() + ": " + error);
        return circuit;
    };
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
constexpr std::size_t large_invariant = 5000; // clauses

// Write the part of the design that a step reads, with the constraints that share a key with it, then those that share
// one with these, and so on for this many rounds. Leaving a constraint out only makes the step harder to prove. With an
// invariant, a violation of it is a bad state, too.
Written write_circuit(aiger& top, const StepCircuit& step, const std::vector<Constraint>& constraints, std::size_t rounds,
                      const fs::path& path, const Invariant* invariant = nullptr) {
    Written result;
    const auto circuit = new_aiger();
    std::set<unsigned> seen{0};
    const auto add = [&](unsigned root) {
        for (Lits stack{root}; !stack.empty();) {
            const auto lit = stack.back() & ~1u;
            stack.pop_back();
            if (!seen.insert(lit).second) continue;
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
    const auto constrain = [&](unsigned lit, Lits& kind) {
        kind.push_back(circuit->num_constraints);
        ::aiger_add_constraint(circuit.get(), lit, nullptr);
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
    ::aiger_add_bad(circuit.get(), bad, nullptr);
    for (const auto lemma : step.lemmas) constrain(lemma, result.now);
    for (const auto lemma : step.past) constrain(lemma, result.strict);
    std::vector<const Constraint*> open;
    for (const auto& constraint : constraints)
        if (!step.dropped.count(constraint.name)) open.push_back(&constraint);
    for (std::size_t round = 0;; ++round) {
        const auto rest = std::partition(open.begin(), open.end(), [&](const Constraint* constraint) {
            return rounds == all_constraints || std::any_of(constraint->keys.begin(), constraint->keys.end(), [&](unsigned key) { return seen.count(key) != 0; });
        });
        result.complete = rest == open.begin();
        if (result.complete || round == rounds) break;
        for (auto constraint = open.begin(); constraint != rest; ++constraint) {
            constrain((*constraint)->lit, result.now);
            result.constraints.push_back(*constraint);
        }
        open.erase(open.begin(), rest);
    }
    write(circuit.get(), path);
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
    Cone result{new_aiger(), Lits(top.maxvar + 1)};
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
    write(cone.circuit.get(), dir / "red.aig");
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

// What a search with ABC found: a run to the bad state, or DIR/inv.aig, an inductive invariant as a circuit whose input k
// is latch k and whose outputs all hold.
struct Found {
    std::optional<Trace> run;
    Lits equal; // the invariant also needs these nets to be equal, see equal_nets
};

// Search with an ABC command. ABC wants latches that start at 0 and no constraints: complement a latch that starts at 1,
// read an uninitialized one from an input until the latch `started' is set, and let the latch `violated' record a
// broken constraint. Nets that are equal to an earlier one are left out.
std::optional<Found> run_abc(const Certification& tools, const aiger& from, const Written& step, Lits equal,
                             const std::string& command, const fs::path& dir, const Stop& stop) {
    const auto search = new_aiger();
    search->maxvar = from.maxvar;
    const Builder to{search.get()};
    const unsigned started = to.fresh();
    ::aiger_add_latch(search.get(), started, 1, "started");
    Lits value(from.maxvar + 1), uninitialized, now, constraints;
    const auto of = [&](unsigned lit) { return value[lit >> 1] ^ (lit & 1); };
    const auto merged = [&](unsigned lit) {
        if (equal.empty() || equal[lit >> 1] == lit) return false;
        value[lit >> 1] = of(equal[lit >> 1]);
        return true;
    };
    for (unsigned i = 0; i < from.num_inputs; ++i) {
        const auto lit = from.inputs[i].lit;
        ::aiger_add_input(search.get(), lit, nullptr);
        if (!merged(lit)) value[lit >> 1] = lit;
    }
    for (unsigned i = 0; i < from.num_latches; ++i) {
        const auto& latch = from.latches[i];
        if (merged(latch.lit)) continue;
        if (latch.reset == latch.lit) {
            uninitialized.push_back(i);
            value[latch.lit >> 1] = to.lor(to.land(started, latch.lit), to.land(started ^ 1, to.input()));
        } else value[latch.lit >> 1] = latch.lit ^ latch.reset;
    }
    for (unsigned i = 0; i < from.num_ands; ++i)
        if (const auto& gate = from.ands[i]; !merged(gate.lhs))
            value[gate.lhs >> 1] = to.land(of(gate.rhs0), of(gate.rhs1));
    for (unsigned i = 0; i < from.num_latches; ++i) {
        const auto& latch = from.latches[i];
        if (!equal.empty() && equal[latch.lit >> 1] != latch.lit) continue;
        const auto name = "L" + std::to_string(i);
        ::aiger_add_latch(search.get(), latch.lit, of(latch.next) ^ (latch.reset == 1), name.c_str());
    }
    for (unsigned i = 0; i < from.num_constraints; ++i) constraints.push_back(of(from.constraints[i].lit));
    for (const auto i : step.now) now.push_back(constraints[i]);
    const auto legal = to.all(constraints), violated = to.fresh();
    ::aiger_add_latch(search.get(), violated, 1, "violated"); // its next state needs its literal
    search->latches[search->num_latches - 1].next = to.lor(violated, legal ^ 1);
    ::aiger_add_output(search.get(), to.all({of(from.bad[0].lit), to.all(now), violated ^ 1}), nullptr);
    const auto model = dir / "model.aig", cubes = dir / "invariant.pla", run = dir / "run", log = dir / "abc.log";
    write(search.get(), model);
    call({tools.abc, "-c", "read_aiger " + model.string() + "; " + command + "; write_cex -a " + run.string()}, log, stop);
    const auto answer = read_file(log);
    if (answer.find("was asserted in frame") != std::string::npos) {
        // One line of register values, then one line of inputs per cycle.
        std::istringstream lines(read_file(run));
        std::string line;
        std::getline(lines, line);
        Trace trace;
        while (std::getline(lines, line) && line.size() == search->num_inputs) {
            auto& cycle = trace.emplace_back();
            for (std::size_t i = 0; i < step.inputs.size(); ++i) cycle[step.inputs[i]] = line[i] == '1';
            if (trace.size() > 1) continue;
            for (std::size_t i = 0; i < uninitialized.size(); ++i)
                cycle[step.latches[uninitialized[i]]] = line[step.inputs.size() + i] == '1';
        }
        return Found{std::move(trace), {}};
    }
    // PDR gives a constant output no verdict of its own; it needs no invariant.
    if (answer.find("Property proved") == std::string::npos && answer.find("All outputs solved") == std::string::npos)
        return std::nullopt;

    const auto invariant = new_aiger();
    const Builder out{invariant.get()};
    Lits latch, reset;
    bool free = false;
    for (unsigned i = 0; i < from.num_latches; ++i) {
        latch.push_back(out.input());
        if (from.latches[i].reset == from.latches[i].lit) free = true;
        else reset.push_back(latch.back() ^ from.latches[i].reset ^ 1);
    }
    // ABC's invariant speaks of the uninitialized latches only after the first step.
    const auto first = free ? out.all(reset) : 0;
    std::istringstream lines(read_file(cubes));
    std::vector<std::string> names;
    for (std::string line; std::getline(lines, line);) {
        std::istringstream words(line);
        std::string word;
        words >> word;
        if (word == ".ilb") while (words >> word) names.push_back(word);
        if (word.empty() || std::string_view("01-").find(word[0]) == std::string_view::npos) continue;
        if (word.size() != names.size()) throw std::runtime_error("cannot read ABC's invariant");
        // The cube is unreachable. One that needs `started' low or `violated' high says nothing here.
        Lits cube;
        bool relevant = true;
        for (std::size_t i = 0; i < names.size(); ++i) {
            if (word[i] == '-') continue;
            const bool high = word[i] == '1';
            if (names[i] == "started") relevant &= high;
            else if (names[i] == "violated") relevant &= !high;
            else {
                const auto k = std::stoul(names[i].substr(1));
                cube.push_back(latch.at(k) ^ !high ^ (from.latches[k].reset == 1));
            }
        }
        if (relevant) ::aiger_add_output(invariant.get(), out.lor(first, out.all(cube) ^ 1), nullptr);
    }
    if (invariant->num_outputs == 0) ::aiger_add_output(invariant.get(), 1, nullptr);
    write(invariant.get(), dir / "inv.aig");
    return Found{std::nullopt, std::move(equal)};
}

// Several searches for one circuit, at most `threads' at a time; the first that finds something ends the others. If they
// have to take turns, all but the main one, PDR on the circuit without its equal nets, are short.
std::optional<Found> search(const Certification& tools, const Written& step, const fs::path& dir, std::size_t threads) {
    struct Engine {
        std::string command;
        bool merge;
        int part; // of the time that is left
    };
    const std::string pdr = "pdr -d -o -I ";
    const std::vector<Engine> engines{{pdr, false, 16}, {"bmc3 -g", false, 16}, {pdr, true, 1}, {"pdr -nc -d -o -I ", false, 1}};
    const auto circuit = new_aiger();
    if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), (dir / "circuit.aig").c_str()))
        throw std::runtime_error(dir.string() + ": " + error);
    std::optional<Found> found;
    std::mutex mutex;
    std::atomic<bool> done{false};
    parallel(engines.size(), threads, [&](std::size_t i) {
        const auto& engine = engines[i];
        const auto now = Clock::now();
        const auto limit = threads >= engines.size() ? tools.deadline : now + (tools.deadline - now) / engine.part;
        const Stop stop = [&done, limit] { return done || Clock::now() >= limit; };
        Lits equal;
        if (engine.merge && !stop()) {
            null_message_handlert silent;
            equal = equal_nets(*circuit, step.now, silent, stop);
        }
        if (stop()) return;
        const auto own = dir / ("search" + std::to_string(i));
        fs::create_directories(own);
        const bool proves = engine.command[0] == 'p';
        auto result = run_abc(tools, *circuit, step, std::move(equal),
                              engine.command + (proves ? (own / "invariant.pla").string() : ""), own, stop);
        // A net that constraints fix may be left out, and the constraint with it: then only proofs count.
        if (engine.merge && circuit->num_constraints && result && result->run) result.reset();
        std::lock_guard<std::mutex> lock(mutex);
        if (result && !done) {
            if (!result->run) fs::rename(own / "inv.aig", dir / "inv.aig");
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
    const int status = call({tools.cadical, "-q", "--lrat", formula.string(), proof.string(), "-P1"}, "/dev/null");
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
        const auto circuit = new_aiger();
        if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), from.c_str()))
            throw std::runtime_error(from.string() + ": " + error);
        const Builder to{circuit.get()};
        Lits same;
        for (unsigned v = 0; v < equal.size(); ++v)
            if (const unsigned a = 2 * v, b = equal[v]; a != b)
                same.push_back(to.land(to.land(a, b ^ 1) ^ 1, to.land(a ^ 1, b) ^ 1));
        const auto all = to.all(same);
        if (path == from) ::aiger_add_constraint(circuit.get(), all, nullptr);
        else circuit->bad[0].lit = all ^ 1;
        write(circuit.get(), path);
    }
}

// Write FILE, the inputs of a run of AIG to its bad state. In the last cycle, the constraints in `strict', by index, need
// not hold.
void write_run(const aiger& aig, const fs::path& file, message_handlert& messages, const Trace& hint, const Lits& strict) {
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
            throw std::runtime_error("the counterexample does not hold for " + file.string());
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
        return;
    }
}

// An obligation of the manifest: a step or its equal nets.
struct Entry {
    std::string id;
    std::size_t hop;
    std::string witness, deps; // deps: besides those of the step
    Lits now;
};

// In the same cycle, a step uses only earlier ones and its own equal nets, so the hops fall along every such use.
std::size_t hop_of(std::size_t step, std::size_t steps) { return 2 * (steps - 1 - step); }

// Write DIR/manifest.json with the hashes of all files in DIR, and before that call `prove' on one without them. The
// modules are placed on the cone, unless it is all of the design.
void write_manifest(const aiger& top, const std::vector<ProofStep>& steps, const std::vector<std::vector<Entry>>& entries,
                    const std::vector<Written>& written, const Cone& part, const std::string& lift, const fs::path& dir,
                    const std::function<void(const fs::path& manifest)>& prove) {
    const bool reduced = part.circuit->maxvar < top.maxvar || part.circuit->num_constraints < top.num_constraints;
    if (reduced) write_cone(part, top, dir);
    std::string obligations;
    for (std::size_t i = 0; i < steps.size(); ++i)
        for (auto [id, hop, witness, deps, now] : entries[i]) {
            for (const auto& [uses, kind] : {std::pair{&steps[i].uses, "same_cycle"}, {&steps[i].past, "strict_past"}})
                for (const auto use : *uses)
                    deps += (deps.empty() ? "" : ", ") + ("{\"id\": \"" + steps[use].id + "\", \"kind\": \"" + kind + "\"}");
            const auto place = [&](const Lits& lits) { return list(reduced ? part.of(lits) : lits); };
            obligations += (obligations.empty() ? "\n  " : ",\n  ") + ("{\"id\": \"" + id + "\", \"hop\": ") +
                           std::to_string(hop) + ", \"circuit\": \"" + id + "/circuit.aig\", \"proofs\": \"" + id +
                           "\",\n   \"latches\": " + place(written[i].latches) + ",\n   \"inputs\": " +
                           place(written[i].inputs) + ",\n   \"deps\": [" + deps + "], \"now\": " + list(now) +
                           ", \"witness\": " + witness + "}";
        }
    const auto manifest = dir / "manifest.json";
    const auto write = [&](const std::string& hashes) {
        std::ofstream out(manifest);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out << "{\"format\": \"vmc-bundle-v1\",\n \"top\": \"top.aag\",\n ";
        if (reduced) out << "\"coi\": {\"circuit\": \"red.aig\", \"map\": \"coi.map\"},\n ";
        out << "\"obligations\": [" << obligations << "]" << lift << hashes << "}\n";
    };
    write("");
    prove(manifest);
    std::map<std::string, std::string> hashes;
    for (const auto& entry : fs::recursive_directory_iterator(dir))
        if (entry.is_regular_file() && entry.path() != manifest)
            hashes[entry.path().lexically_relative(dir).string()] = sha256(read_file(entry.path()));
    std::string text;
    for (const auto& [file, hash] : hashes)
        text += (text.empty() ? "" : ",\n  ") + ("\"" + file + "\": \"" + hash + "\"");
    write(",\n \"sha256\": {\n  " + text + "}");
}

} // namespace

std::shared_ptr<aiger> read_top(const fs::path& dir) {
    auto top = new_aiger();
    const auto path = dir / "top.aag";
    if (const char* error = ::aiger_open_and_read_from_file(top.get(), path.c_str())) throw std::runtime_error(error);
    if (top->num_bad != 1) throw std::runtime_error("the goal is not a single bad state");
    return top;
}

void write_counterexample(const aiger& aig, const fs::path& dir, message_handlert& messages, const Trace& hint) {
    write_run(aig, dir / "witness", messages, hint, {});
}

std::optional<Trace> write_proof(aiger& top, const std::vector<StepCircuit>& circuits, const std::set<unsigned>& defined,
                                 const Certification& plan, const fs::path& dir, std::size_t threads) {
    const auto& steps = plan.steps;
    const auto constraints = read_constraints(top, defined);
    std::vector<std::vector<Entry>> entries(steps.size());
    std::vector<Written> written(steps.size());
    std::optional<Trace> refuted; // only a proof of one step without cuts is about the runs of the design
    const auto spare = std::max<std::size_t>(1, threads / steps.size());
    parallel(steps.size(), threads, [&](std::size_t i) {
        const auto& step = steps[i];
        const auto own = dir / step.id;
        const auto hop = hop_of(i, steps.size());
        fs::create_directories(own);
        // Most constraints have nothing to do with the property: add more of them until they suffice.
        const auto inductive = [&](std::uint64_t depth, const Invariant* invariant) {
            written[i].complete = false;
            for (std::size_t rounds = 0; !written[i].complete; rounds = rounds ? 2 * rounds : 1) {
                written[i] = write_circuit(top, circuits[i], constraints, rounds, own / "circuit.aig", invariant);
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
        if (large) {
            if (inductive(1, &*known)) return;
            written[i] = write_circuit(top, circuits[i], constraints, constraints.size(), own / "circuit.aig");
        }
        if (plan.abc.empty())
            throw std::runtime_error(step.property + " is not " + std::to_string(step.depth) +
                                     "-inductive, and yosys-abc, which finds invariants, is not in PATH; set CRISP_ABC");
        auto found = search(plan, written[i], own, spare);
        if (!found) throw std::runtime_error("ABC found no invariant for " + step.property);
        if (found->run) {
            if (steps.size() > 1 || !step.cuts.empty())
                throw std::runtime_error(step.property + " does not hold in " + step.id);
            refuted = std::move(found->run);
            return;
        }
        Entry entry{step.id, hop, '"' + step.id + "/inv.aig\"", "", written[i].now};
        if (!found->equal.empty()) {
            const auto id = step.id + ".equal";
            fs::create_directories(dir / id);
            write_equal(own / "circuit.aig", found->equal, dir / id / "circuit.aig");
            entries[i] = {{id, hop + 1, "{\"k\": 1}", "", written[i].now}};
            entry.now.push_back(written[i].now.size() + written[i].strict.size());
            entry.deps = "{\"id\": \"" + id + "\", \"kind\": \"same_cycle\"}";
        }
        entries[i].push_back(std::move(entry));
    });
    if (refuted) return refuted;

    write_manifest(top, steps, entries, written, cone(top, circuits, written, constraints, false),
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

void write_blame(aiger& top, const std::vector<StepCircuit>& circuits, const std::vector<Trace>& violations,
                 const Certification& plan, const fs::path& dir, std::size_t threads) {
    const auto& steps = plan.steps;
    const auto constraints = read_constraints(top, {});
    std::vector<std::vector<Entry>> entries(steps.size());
    std::vector<Written> written(steps.size());
    parallel(steps.size(), threads, [&](std::size_t i) {
        const auto own = dir / steps[i].id, file = own / "circuit.aig";
        fs::create_directories(own);
        // All constraints, or a run that breaks a missing one would blame the module.
        written[i] = write_circuit(top, circuits[i], constraints, all_constraints, file);
        entries[i] = {{steps[i].id, hop_of(i, steps.size()), "{\"k\": 1}", "", written[i].now}};
        if (steps[i].violation.empty()) return;
        // The trace has the values of the design's literals; the file has numbers of its own.
        const auto circuit = new_aiger();
        if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), file.c_str()))
            throw std::runtime_error(file.string() + ": " + error);
        Trace run(violations[i].size());
        for (std::size_t t = 0; t < run.size(); ++t) {
            const auto place = [&](const Lits& lits, const aiger_symbol* symbols) {
                for (std::size_t k = 0; k < lits.size(); ++k)
                    if (const auto found = violations[i][t].find(lits[k]); found != violations[i][t].end())
                        run[t][symbols[k].lit] = found->second;
            };
            place(written[i].inputs, circuit->inputs);
            if (t == 0) place(written[i].latches, circuit->latches);
        }
        null_message_handlert silent;
        write_run(*circuit, own / "witness", silent, run, written[i].strict);
    });

    // A counterexample carries over from the cone only if it has all constraints.
    const auto part = cone(top, circuits, written, constraints, true);
    write_manifest(top, steps, entries, written, part, "", dir, [&](const fs::path&) {
        if (plan.abc.empty()) return;
        // The run is one of the circuit that the modules are placed on.
        const auto& host = fs::exists(dir / "red.aig") ? *part.circuit : top;
        Written all;
        for (unsigned i = 0; i < host.num_inputs; ++i) all.inputs.push_back(host.inputs[i].lit);
        for (unsigned i = 0; i < host.num_latches; ++i) all.latches.push_back(host.latches[i].lit);
        for (unsigned i = 0; i < host.num_constraints; ++i) all.now.push_back(i);
        const auto now = Clock::now();
        const auto limit = std::min(now + std::chrono::seconds(30), now + (plan.deadline - now) / 4);
        const auto search = dir / "search";
        fs::create_directories(search);
        const auto found = run_abc(plan, host, all, {}, "bmc3 -g", search, [&] { return Clock::now() >= limit; });
        fs::remove_all(search);
        null_message_handlert silent;
        if (found && found->run) write_run(host, dir / "witness", silent, *found->run, {});
    });
}
} // namespace crisp::check
