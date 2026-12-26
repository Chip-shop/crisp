// The IC3 component on random circuits that are small enough to visit all of their states, and its backends on programs that
// misbehave. make test-ic3 builds this with the address and undefined behavior sanitizers.

#include "check/lrat.hpp"
#include "ic3/backend.hpp"
#include "ic3/circuit.hpp"
#include "ic3/ic3.hpp"

#include <array>
#include <chrono>
#include <csignal>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <thread>

#include <sys/wait.h>
#include <unistd.h>

namespace {
using namespace crisp::ic3;
namespace fs = std::filesystem;
using Lits = std::vector<unsigned>;

void require(bool condition, const std::string& what) {
    if (!condition) throw std::runtime_error(what);
}
template <typename Work> void fails(const Work& work, const std::string& what) {
    try {
        work();
    } catch (const std::runtime_error&) {
        return;
    }
    throw std::runtime_error("accepted " + what);
}

// The values of all variables for a state and inputs, each given as a number with one bit for each.
class Values {
public:
    Values(const aiger& model, unsigned state, unsigned inputs) : model_(model), value_(std::size_t(model.maxvar) + 1) {
        for (unsigned i = 0; i < model.num_latches; ++i) value_[model.latches[i].lit >> 1] = state >> i & 1;
        for (unsigned i = 0; i < model.num_inputs; ++i) value_[model.inputs[i].lit >> 1] = inputs >> i & 1;
        for (const auto i : gate_order(model)) value_[model.ands[i].lhs >> 1] = (*this)(model.ands[i].rhs0) && (*this)(model.ands[i].rhs1);
    }
    bool operator()(unsigned lit) const { return value_.at(lit >> 1) != bool(lit & 1); }
    bool legal() const {
        for (unsigned i = 0; i < model_.num_constraints; ++i) if (!(*this)(model_.constraints[i].lit)) return false;
        return true;
    }
    bool bad() const {
        for (const auto lit : bad_states(model_)) if ((*this)(lit)) return true;
        return false;
    }
    unsigned next() const {
        unsigned state = 0;
        for (unsigned i = 0; i < model_.num_latches; ++i) state |= unsigned((*this)(model_.latches[i].next)) << i;
        return state;
    }

private:
    const aiger& model_;
    std::vector<char> value_;
};

bool initial(const aiger& model, unsigned state) {
    for (unsigned i = 0; i < model.num_latches; ++i)
        if (const auto reset = model.latches[i].reset; reset <= 1 && (state >> i & 1) != reset) return false;
    return true;
}

bool reaches_bad(const aiger& model) {
    std::vector<char> seen(std::size_t(1) << model.num_latches);
    std::deque<unsigned> open;
    for (unsigned s = 0; s < seen.size(); ++s) if (initial(model, s)) seen[s] = true, open.push_back(s);
    for (; !open.empty(); open.pop_front())
        for (unsigned i = 0; i < 1u << model.num_inputs; ++i) {
            const Values value(model, open.front(), i);
            if (!value.legal()) continue;
            if (value.bad()) return true;
            if (const auto next = value.next(); !seen[next]) seen[next] = true, open.push_back(next);
        }
    return false;
}

// The obligations that vmc-check states for the two kinds of certificate.
bool certifies(const aiger& model, const aiger& certificate) {
    const unsigned states = 1u << model.num_latches, inputs = 1u << model.num_inputs;
    if (is_invariant(certificate)) {
        require(certificate.num_inputs == model.num_latches && certificate.num_outputs > 0, "the shape of an invariant");
        std::vector<char> holds(states, true);
        for (unsigned s = 0; s < states; ++s) {
            const Values value(certificate, 0, s);
            for (unsigned i = 0; i < certificate.num_outputs; ++i) if (!value(certificate.outputs[i].lit)) holds[s] = false;
            if (initial(model, s) && !holds[s]) return false;
        }
        for (unsigned s = 0; s < states; ++s)
            for (unsigned i = 0; holds[s] && i < inputs; ++i)
                if (const Values value(model, s, i); value.legal() && (value.bad() || !holds[value.next()])) return false;
        return true;
    }
    require(certificate.num_latches == model.num_latches && certificate.num_inputs == model.num_inputs &&
                certificate.num_constraints == model.num_constraints && certificate.num_bad == 1, "the shape of a copy");
    std::vector<char> fails(states); // for some legal inputs
    for (unsigned s = 0; s < states; ++s)
        for (unsigned i = 0; i < inputs; ++i) {
            const Values value(certificate, s, i), original(model, s, i);
            require(value.legal() == original.legal() && value.next() == original.next(), "a copy behaves differently");
            require(value.bad() || !original.bad(), "a copy has a weaker property");
            if (value.legal() && value.bad()) fails[s] = true;
        }
    for (unsigned s = 0; s < states; ++s) {
        if (initial(model, s) && fails[s]) return false;
        for (unsigned i = 0; i < inputs; ++i)
            if (const Values value(certificate, s, i); value.legal() && !value.bad() && fails[value.next()]) return false;
    }
    return true;
}

std::shared_ptr<aiger> random_circuit(std::mt19937& random) {
    const auto below = [&](unsigned n) { return unsigned(random() % n); };
    const auto model = new_circuit();
    const Builder to{model.get()};
    Lits lits{0}, latches;
    for (unsigned i = below(4); i-- > 0;) lits.push_back(to.input());
    for (unsigned i = below(6); i-- > 0;) {
        latches.push_back(to.fresh());
        ::aiger_add_latch(model.get(), latches.back(), 0, nullptr);
        ::aiger_add_reset(model.get(), latches.back(), std::array<unsigned, 5>{0, 0, 0, 1, latches.back()}[below(5)]);
    }
    lits.insert(lits.end(), latches.begin(), latches.end());
    const auto any = [&] { return lits[below(unsigned(lits.size()))] ^ below(2); };
    for (unsigned i = below(20); i-- > 0;) lits.push_back(to.land(any(), any()));
    for (unsigned i = 0; i < model->num_latches; ++i) model->latches[i].next = any();
    const auto both = [&] { return to.land(any(), any()); };
    if (below(8) == 0) {
        ::aiger_add_output(model.get(), both(), nullptr); // a file without the sections of AIGER 1.9
        return model;
    }
    for (unsigned i = below(3); i-- > 0;) ::aiger_add_constraint(model.get(), below(3) ? both() ^ 1 : any(), nullptr);
    for (unsigned i = 1 + below(2); i-- > 0;) ::aiger_add_bad(model.get(), both(), nullptr);
    return model;
}

void judge(const aiger& model, const Answer& answer, const std::string& name) {
    const bool reached = reaches_bad(model);
    if (const auto* safe = std::get_if<Safe>(&answer)) {
        require(!reached, name + ": a wrong proof");
        require(certifies(model, *safe->certificate), name + ": a wrong certificate");
        require(certifies(model, *strengthen(model, *safe->certificate)), name + ": a wrong strengthened property");
    } else if (const auto* unsafe = std::get_if<Unsafe>(&answer)) {
        auto run = *unsafe;
        require(reached && replay(model, run) && run.inputs.size() == unsafe->inputs.size(), name + ": a wrong run");
    } else throw std::runtime_error(name + ": " + std::get<Unknown>(answer).reason);
}

const Stop never;

void random_circuits(const fs::path& dir) {
    std::size_t safe = 0, invariants = 0;
    const char* program = std::getenv("CRISP_ABC");
    for (unsigned seed = 0; seed < 4000; ++seed) {
        std::mt19937 random(seed);
        const auto model = random_circuit(random);
        const auto name = "circuit " + std::to_string(seed);
        for (const bool thorough : {false, true}) {
            const auto answer = check(*model, never, thorough);
            judge(*model, answer, name);
            if (const auto* proof = std::get_if<Safe>(&answer)) ++safe, invariants += is_invariant(*proof->certificate);
        }
        if (program && *program && seed < 200) judge(*model, abc(program, "pdr")->search(*model, dir, never), name + " (ABC)");
        // Files keep the circuit; an ASCII file may have its gates in any order.
        if (seed % 10 == 0)
            for (const auto* file : {"model.aig", "model.aag"}) {
                write_circuit(*copy(*model), dir / file);
                judge(*model, check(*read_circuit(dir / file), never), name + " from " + file);
            }
    }
    require(safe > 1000 && safe < 7000 && invariants > 100 && invariants < safe, "the circuits do not cover both answers");
}

std::shared_ptr<aiger> parse(const fs::path& file, const std::string& text) {
    std::ofstream(file) << text;
    return read_circuit(file);
}

// Two bits that count 0, 1, 2, 0, ...; `limit' is the bad state.
std::string counter(const char* limit) {
    return std::string("aag 6 0 2 0 4 1\n2 10\n4 6\n") + limit + "\n10 8 8\n8 3 5\n6 2 5\n12 2 4\n";
}

void files(const fs::path& dir) {
    // The gate 10 comes before those it reads.
    judge(*parse(dir / "a.aag", counter("12")), builtin()->search(*parse(dir / "a.aag", counter("12")), dir, never), "counter");
    fails([&] { gate_order(*parse(dir / "a.aag", "aag 3 1 0 1 2\n2\n4\n4 6 2\n6 4 2\n")); }, "a cycle of gates");
    fails([&] { parse(dir / "a.aag", "aag 1 1 0 1\n2\n2\n"); }, "a broken header");
    fails([&] { read_circuit(dir / "none.aig"); }, "a missing file");
    const auto run = [&](const std::string& text) {
        std::ofstream(dir / "run") << text;
        return read_run(dir / "run");
    };
    const auto found = run("1\nb0\n01\n1\n0\n.\n");
    require(found.state == std::vector<bool>{false, true} && found.inputs.size() == 2, "a run is not read");
    write_run(found, dir / "again");
    require(read_run(dir / "again").inputs == found.inputs, "a run changes in a file");
    for (const auto* text : {"", "0\nb0\n.\n", "1\nb0\n0z\n1\n.\n", "1\nb0\n01\n1\n"}) fails([&] { run(text); }, "a broken run");

    // The latches of a certificate in Certifaiger's format may have any order; symbols say what they are.
    const auto model = parse(dir / "a.aag", counter("12"));
    const auto named = parse(dir / "b.aag", "aag 3 0 2 0 1 1\n2 2\n4 4\n6\n6 2 4\nl0 = 4\nl1 = 2\n");
    require(certifies(*model, *strengthen(*model, *named)), "a certificate with symbols is not understood");
    const auto unknown = parse(dir / "b.aag", "aag 3 0 2 0 1 1\n2 2\n4 4\n6\n6 2 4\nl0 = 4\nl1 = 90\n");
    fails([&] { strengthen(*model, *unknown); }, "a certificate about another model");
    fails([&] { strengthen(*model, *parse(dir / "b.aag", "aag 1 1 0 1 0\n2\n3\n")); }, "an invariant with too few latches");
}

// Whether all processes whose numbers are in the file end soon.
bool ended(const fs::path& file, std::size_t count) {
    for (int wait = 0; wait < 500; ++wait, std::this_thread::sleep_for(std::chrono::milliseconds(10))) {
        std::ifstream in(file);
        std::size_t known = 0;
        bool alive = false;
        for (pid_t pid; in >> pid; ++known) alive |= ::kill(pid, 0) == 0;
        if (known == count && !alive) return true;
    }
    return false;
}

void programs(const fs::path& dir) {
    const auto model = parse(dir / "a.aag", counter("12"));
    const auto shell = [](const std::string& script) {
        return external({"/bin/sh", "-c", script, "sh", "{model}", "{certificate}"});
    };
    const auto search = [&](const std::string& script, const Stop& stop = never) {
        fs::remove_all(dir / "scratch");
        fs::create_directory(dir / "scratch");
        return shell(script)->search(*model, dir / "scratch", stop);
    };
    judge(*model, search("printf 'aag 3 2 0 1 1\\n2\\n4\\n7\\n6 2 4\\n' > $2; exit 9"), "a program with a proof");
    judge(*parse(dir / "c.aag", counter("4")), search("printf '1\\nb0\\n00\\n\\n\\n\\n.\\n' > $2"), "a program with a run");
    const auto unknown = [&](const Answer& answer, const std::string& reason) {
        const auto* found = std::get_if<Unknown>(&answer);
        require(found && found->reason.find(reason) != std::string::npos, "expected no answer: " + reason);
    };
    unknown(search("echo out of ideas; exit 3"), "(exit status 3): out of ideas");
    unknown(search("kill -9 $$"), "(exit status 137)");
    fails([&] { external({(dir / "none").string(), "{certificate}"})->search(*model, dir, never); }, "a missing program");
    fails([&] { search("echo aig garbage > $2"); }, "a broken certificate");
    // A wrong certificate comes back as it is: only the checks of certify.cpp can tell.
    const auto lie = search("printf 'aag 2 2 0 1 0\\n2\\n4\\n1\\n' > $2");
    require(!certifies(*model, *std::get<Safe>(lie).certificate), "a wrong certificate is accepted");

    // No process stays behind: after the end of the program, a stop, or the death of Crisp.
    const auto pids = dir / "pids";
    const auto leave = "sleep 100 & echo $! > " + pids.string() + "; sh -c 'echo $$ >> " + pids.string() + "; exec sleep 100' & sleep .1; ";
    search(leave);
    require(ended(pids, 2), "a finished program leaves processes");
    const auto limit = std::chrono::steady_clock::now() + std::chrono::milliseconds(300);
    unknown(search(leave + "wait", [&] { return std::chrono::steady_clock::now() >= limit; }), "stopped");
    require(ended(pids, 2), "a stopped program leaves processes");
    fs::remove(pids);
    const auto child = ::fork();
    if (child == 0) {
        search(leave + "wait");
        ::_exit(0);
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(300));
    ::kill(child, SIGKILL);
    ::waitpid(child, nullptr, 0);
    require(ended(pids, 2), "processes outlive Crisp");
}

// Two registers of 4 bits load two inputs if these are in order, and a > b is bad. An invariant needs 15 clauses, so IC3
// shows that the property is inductive instead: by itself; or only since the latch `off' stays 0; or it is not, as that
// latch can become 1.
enum class Off { unused, constant, input };
std::shared_ptr<aiger> comparator(Off kind) {
    const auto model = new_circuit();
    const Builder to{model.get()};
    const auto off = to.fresh();
    ::aiger_add_latch(model.get(), off, off, nullptr);
    Lits x, y, a, b;
    for (int i = 0; i < 4; ++i) x.push_back(to.input()), y.push_back(to.input());
    for (int i = 0; i < 8; ++i) {
        const auto latch = to.fresh();
        (i % 2 ? b : a).push_back(latch);
        ::aiger_add_latch(model.get(), latch, 0, nullptr);
    }
    const auto greater = [&](const Lits& p, const Lits& q) {
        unsigned result = 0;
        for (int i = 0; i < 4; ++i) result = to.lor(to.land(p[i], q[i] ^ 1), to.land(to.lor(p[i], q[i] ^ 1), result));
        return result;
    };
    if (kind == Off::input) ::aiger_is_latch(model.get(), off)->next = x[0];
    const auto load = kind == Off::unused ? greater(x, y) ^ 1 : to.lor(greater(x, y) ^ 1, off);
    for (int i = 0; i < 4; ++i)
        for (const auto& [from, latch] : {std::pair{x[i], a[i]}, {y[i], b[i]}})
            ::aiger_is_latch(model.get(), latch)->next = to.lor(to.land(load, from), to.land(load ^ 1, latch));
    ::aiger_add_bad(model.get(), greater(a, b), nullptr);
    return model;
}

void stopping() {
    // A shift register of 40 bits that starts at 0 and gets any input: deep enough to be stopped.
    const auto model = new_circuit();
    const Builder to{model.get()};
    auto last = to.input();
    for (int i = 0; i < 40; ++i) {
        const auto latch = to.fresh();
        ::aiger_add_latch(model.get(), latch, last, nullptr);
        last = latch;
    }
    ::aiger_add_bad(model.get(), last, nullptr);
    int asked = 0;
    require(std::holds_alternative<Unknown>(check(*model, [&] { return ++asked > 20; })), "a search does not stop");
    const auto answer = check(*model, never);
    require(std::holds_alternative<Unsafe>(answer) && std::get<Unsafe>(answer).inputs.size() == 41, "a run of 41 cycles");
}

// The structural prover reads only formulas that are complete and use the variables that they declare.
void formulas(const fs::path& dir) {
    const auto cnf = dir / "formula.cnf";
    const auto prove = [&](const std::string& text) {
        std::ofstream(cnf) << text;
        return crisp::check::prove_by_structure(cnf, dir / "formula.lrat");
    };
    require(prove("p cnf 1 2\n1 0\n-1 0\n"), "a contradiction has a proof");
    require(!prove("p cnf 2 1\n1 2 0"), "a formula that holds has no proof");
    for (const std::string text :
         {"", "p cnf 1", "p dnf 1 1\n1 0\n", "p cnf 1 1\n2 0\n", "p cnf 1 2\n1 0\n-2 0\n", "p cnf 1 1\n1", "p cnf 1 2\n1 0\n",
          "p cnf 1 1\n18446744073709551617 0\n", "p cnf 1 1\n1- 0\n", "p cnf 1 1\n--1 0\n", "p cnf 1 1\n- 1 0\n",
          "p cnf 1 1\nx1 0\n", "p cnf 1 1000000000000\n1 0\n", "p cnf 1 -1\n1 0\n", "p cnf 2147483647 1\n2147483647 0\n"})
        fails([&] { prove(text); }, "the formula " + text);
}
} // namespace

int main() {
    auto name = (fs::temp_directory_path() / "crisp-test-ic3.XXXXXX").string();
    if (!::mkdtemp(name.data())) return 1;
    int status = 0;
    try {
        files(name);
        formulas(name);
        for (const auto kind : {Off::unused, Off::constant, Off::input}) {
            const auto answer = check(*comparator(kind), never);
            judge(*comparator(kind), answer, "comparator");
            const auto* safe = std::get_if<Safe>(&answer);
            require(!safe || !is_invariant(*safe->certificate), "a comparator needs no property");
        }
        stopping();
        programs(name);
        random_circuits(name);
        std::cout << "test-ic3: passed\n";
    } catch (const std::exception& error) {
        std::cerr << "test-ic3: " << error.what() << '\n';
        status = 1;
    }
    fs::remove_all(name);
    return status;
}
