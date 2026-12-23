#include "certify.hpp"
#include "sha256.hpp"

#include <solvers/sat/satcheck.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <exception>
#include <fstream>
#include <iterator>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <thread>
#include <utility>

#include <fcntl.h>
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

// Run a program with its output in `log'; returns its exit status. It ends with this worker's process group.
int call(std::vector<std::string> args, const fs::path& log) {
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
    while (::waitpid(pid, &status, 0) < 0)
        if (errno != EINTR) throw std::runtime_error("cannot wait for " + args[0]);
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

// Write the part of the design that a step reads. `latches' and `inputs' receive its registers and inputs, in the
// order of the file. Returns the number of constraints. Leaving one out only makes the step harder to prove.
std::size_t write_circuit(aiger& top, const StepCircuit& step, const std::vector<Constraint>& constraints,
                          const fs::path& path, Lits& latches, Lits& inputs) {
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
                latches.push_back(lit);
                stack.push_back(latch->next);
            } else {
                const auto* input = ::aiger_is_input(&top, lit);
                ::aiger_add_input(circuit.get(), lit, input ? input->name : nullptr);
                inputs.push_back(lit);
            }
        }
    };
    ::aiger_add_bad(circuit.get(), step.bad, nullptr);
    add(step.bad);
    for (const auto lemma : step.lemmas) {
        ::aiger_add_constraint(circuit.get(), lemma, nullptr);
        add(lemma);
    }
    std::vector<const Constraint*> open;
    for (const auto& constraint : constraints)
        if (!step.dropped.count(constraint.name)) open.push_back(&constraint);
    for (bool changed = true; std::exchange(changed, false);)
        for (auto& constraint : open) {
            if (!constraint || std::none_of(constraint->keys.begin(), constraint->keys.end(),
                                            [&](unsigned key) { return seen.count(key) != 0; })) continue;
            ::aiger_add_constraint(circuit.get(), constraint->lit, nullptr);
            add(constraint->lit);
            constraint = nullptr;
            changed = true;
        }
    write(circuit.get(), path);
    return circuit->num_constraints;
}

// An inductive invariant from ABC's PDR, as a circuit whose input k is latch k of `path' and whose outputs all hold.
// ABC wants latches that start at 0 and no constraints: complement a latch that starts at 1, read an uninitialized
// one from an input until the latch `started' is set, and let the latch `violated' record a broken constraint.
void write_invariant(const Certification& tools, const fs::path& path, const fs::path& dir) {
    const auto circuit = new_aiger();
    if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), path.c_str()))
        throw std::runtime_error(path.string() + ": " + error);
    const auto* from = circuit.get();
    const auto search = new_aiger();
    search->maxvar = from->maxvar;
    const Builder to{search.get()};
    const unsigned started = to.fresh();
    ::aiger_add_latch(search.get(), started, 1, "started");
    Lits value(from->maxvar + 1), constraints;
    for (unsigned v = 0; v <= from->maxvar; ++v) value[v] = 2 * v;
    const auto of = [&](unsigned lit) { return value[lit >> 1] ^ (lit & 1); };
    for (unsigned i = 0; i < from->num_inputs; ++i) ::aiger_add_input(search.get(), from->inputs[i].lit, nullptr);
    for (unsigned i = 0; i < from->num_latches; ++i) {
        const auto& latch = from->latches[i];
        if (latch.reset == latch.lit)
            value[latch.lit >> 1] = to.lor(to.land(started, latch.lit), to.land(started ^ 1, to.input()));
        else value[latch.lit >> 1] = latch.lit ^ latch.reset;
    }
    for (unsigned i = 0; i < from->num_ands; ++i)
        ::aiger_add_and(search.get(), from->ands[i].lhs, of(from->ands[i].rhs0), of(from->ands[i].rhs1));
    for (unsigned i = 0; i < from->num_latches; ++i) {
        const auto& latch = from->latches[i];
        const auto name = "L" + std::to_string(i);
        ::aiger_add_latch(search.get(), latch.lit, of(latch.next) ^ (latch.reset == 1), name.c_str());
    }
    for (unsigned i = 0; i < from->num_constraints; ++i) constraints.push_back(of(from->constraints[i].lit));
    const auto legal = to.all(constraints), violated = to.fresh();
    ::aiger_add_latch(search.get(), violated, 1, "violated"); // its next state needs its literal
    search->latches[search->num_latches - 1].next = to.lor(violated, legal ^ 1);
    ::aiger_add_output(search.get(), to.all({of(from->bad[0].lit), legal, violated ^ 1}), nullptr);
    const auto model = dir / "pdr.aig", cubes = dir / "pdr.pla", log = dir / "pdr.log";
    write(search.get(), model);
    call({tools.abc, "-c", "read_aiger " + model.string() + "; pdr -d -o -I " + cubes.string()}, log);
    if (read_file(log).find("Property proved") == std::string::npos)
        throw std::runtime_error("ABC's PDR found no invariant for " + path.string());

    const auto invariant = new_aiger();
    const Builder out{invariant.get()};
    Lits latch, reset;
    bool free = false;
    for (unsigned i = 0; i < from->num_latches; ++i) {
        latch.push_back(out.input());
        if (from->latches[i].reset == from->latches[i].lit) free = true;
        else reset.push_back(latch.back() ^ from->latches[i].reset ^ 1);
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
                cube.push_back(latch.at(k) ^ !high ^ (from->latches[k].reset == 1));
            }
        }
        if (relevant) ::aiger_add_output(invariant.get(), out.lor(first, out.all(cube) ^ 1), nullptr);
    }
    write(invariant.get(), dir / "inv.aig");
    for (const auto& file : {model, cubes, log}) fs::remove(file);
}

// Write FORMULA.lrat, a refutation of FORMULA.cnf. Returns false if the formula is satisfiable.
bool refute(const Certification& tools, const fs::path& formula) {
    const auto proof = fs::path(formula).replace_extension(".lrat");
    const int status = call({tools.cadical, "-q", "--lrat", formula.string(), proof.string()}, "/dev/null");
    if (status == 20) return true;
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

// The local proof of one step: k-induction up to its depth, with the proofs, or else an invariant.
// Returns the manifest's witness field.
std::string find_witness(const Certification& tools, const ProofStep& step, const fs::path& dir) {
    const auto circuit = dir / "circuit.aig";
    for (std::uint64_t k = 1;; k = std::min(2 * k, step.depth)) {
        write_obligations(tools, {"kind", circuit.string(), dir.string(), std::to_string(k)}, dir);
        auto cases = formulas(dir);
        // The step first: it decides whether k is large enough.
        std::partition(cases.begin(), cases.end(), [](const fs::path& f) { return f.stem() == "kstep"; });
        const bool inductive = std::all_of(cases.begin(), cases.end(), [&](const auto& f) { return refute(tools, f); });
        for (const auto& formula : cases) {
            fs::remove(formula);
            if (!inductive) fs::remove(fs::path(formula).replace_extension(".lrat"));
        }
        if (inductive) return "{\"k\": " + std::to_string(k) + "}";
        if (k >= step.depth) break;
    }
    if (tools.abc.empty())
        throw std::runtime_error(step.property + " is not " + std::to_string(step.depth) +
                                 "-inductive, and yosys-abc, which finds invariants, is not in PATH; set CRISP_ABC");
    write_invariant(tools, circuit, dir);
    return '"' + step.id + "/inv.aig\"";
}

std::string list(const Lits& items) {
    std::string text;
    for (const auto item : items) text += (text.empty() ? "" : ", ") + std::to_string(item);
    return "[" + text + "]";
}

} // namespace

std::shared_ptr<aiger> read_top(const fs::path& dir) {
    auto top = new_aiger();
    const auto path = dir / "top.aag";
    if (const char* error = ::aiger_open_and_read_from_file(top.get(), path.c_str())) throw std::runtime_error(error);
    if (top->num_bad != 1) throw std::runtime_error("the goal is not a single bad state");
    return top;
}

void write_counterexample(const aiger& aig, const fs::path& dir, message_handlert& messages) {
    for (std::size_t frames = 1;; frames *= 2) {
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
            for (unsigned i = 0; i < aig.num_constraints; ++i)
                legal = solver.land(legal, of(t, aig.constraints[i].lit));
            bad.push_back(solver.land(legal, of(t, aig.bad[0].lit)));
        }
        solver.l_set_to_true(solver.lor(bad));
        if (solver.prop_solve() != propt::resultt::P_SATISFIABLE) continue;
        const auto digit = [&](literalt lit) { return solver.l_get(lit).is_true() ? '1' : '0'; };
        std::ofstream out(dir / "witness");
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

void write_proof(aiger& top, const std::vector<StepCircuit>& circuits, const std::set<unsigned>& defined,
                 const Certification& plan, const fs::path& dir, std::size_t threads) {
    const auto& steps = plan.steps;
    const auto constraints = read_constraints(top, defined);
    std::vector<std::string> entries(steps.size());
    for (std::size_t i = 0; i < steps.size(); ++i) {
        const auto& step = steps[i];
        fs::create_directories(dir / step.id);
        Lits latches, inputs;
        Lits now(write_circuit(top, circuits[i], constraints, dir / step.id / "circuit.aig", latches, inputs));
        std::iota(now.begin(), now.end(), 0);
        std::string deps;
        for (const auto use : step.uses)
            deps += (deps.empty() ? "" : ", ") + ("{\"id\": \"" + steps[use].id + "\", \"kind\": \"same_cycle\"}");
        // A step uses only earlier ones, so the hops fall along every use.
        entries[i] = "{\"id\": \"" + step.id + "\", \"hop\": " + std::to_string(steps.size() - 1 - i) +
                     ", \"circuit\": \"" + step.id + "/circuit.aig\", \"proofs\": \"" + step.id +
                     "\",\n   \"latches\": " + list(latches) + ",\n   \"inputs\": " + list(inputs) +
                     ",\n   \"deps\": [" + deps + "], \"now\": " + list(now);
    }
    parallel(steps.size(), threads, [&](std::size_t i) {
        entries[i] += ", \"witness\": " + find_witness(plan, steps[i], dir / steps[i].id) + "}";
    });

    const auto manifest = dir / "manifest.json";
    const auto write_manifest = [&](const std::string& hashes) {
        std::ofstream out(manifest);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out << "{\"format\": \"vmc-bundle-v1\",\n \"top\": \"top.aag\",\n \"obligations\": [";
        for (std::size_t i = 0; i < entries.size(); ++i) out << (i ? ",\n  " : "\n  ") << entries[i];
        out << "],\n \"lift\": [\"" << steps.back().id << "\"]" << hashes << "}\n";
    };
    write_manifest("");
    write_obligations(plan, {"compose", manifest.string()}, dir);
    const auto open = formulas(dir);
    parallel(open.size(), threads, [&](std::size_t i) {
        if (!fs::exists(fs::path(open[i]).replace_extension(".lrat")) && !refute(plan, open[i]))
            throw std::runtime_error("the proof obligation " +
                                     open[i].lexically_relative(dir).replace_extension().string() + " does not hold");
        fs::remove(open[i]);
    });
    std::map<std::string, std::string> hashes;
    for (const auto& entry : fs::recursive_directory_iterator(dir))
        if (entry.is_regular_file() && entry.path() != manifest)
            hashes[entry.path().lexically_relative(dir).string()] = sha256(read_file(entry.path()));
    std::string text;
    for (const auto& [file, hash] : hashes)
        text += (text.empty() ? "" : ",\n  ") + ("\"" + file + "\": \"" + hash + "\"");
    write_manifest(",\n \"sha256\": {\n  " + text + "}");
}

} // namespace crisp::check
