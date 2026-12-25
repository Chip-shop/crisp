#include "ic3.hpp"

#include "circuit.hpp"
#include "cone_solver.hpp"

#include <minisat/mtl/XAlloc.h>

#include <algorithm>
#include <limits>
#include <new>
#include <queue>
#include <set>
#include <stdexcept>

namespace crisp::ic3 {
namespace {

// A cube is a set of literals of latches, all true; a clause the same with one true.
using Cube = Lits;

Lits negation(Lits lits) {
    for (auto& lit : lits) lit ^= 1;
    return lits;
}

// Sorted, with a set of its literals modulo 64 as a quick test.
struct Clause {
    Lits lits;
    std::uint64_t signature = 0;

    explicit Clause(Lits literals) : lits(std::move(literals)) {
        std::sort(lits.begin(), lits.end());
        for (const auto lit : lits) signature |= std::uint64_t(1) << (lit & 63);
    }
    bool subsumes(const Clause& other) const {
        return lits.size() <= other.lits.size() && !(signature & ~other.signature) &&
               std::includes(other.lits.begin(), other.lits.end(), lits.begin(), lits.end());
    }
};

struct Latch {
    Lit now, next;
    std::optional<bool> reset; // none: it starts with any value
    std::optional<bool> start; // its value in each initial state that satisfies the constraints, if there is only one
    std::size_t index;         // in the AIGER file
    float activity = 0;        // how often it was part of a clause, lately
};

// A state of the cube with these inputs satisfies the constraints and leads to the next cube, or to a bad state.
struct Step {
    Cube cube;
    Lits inputs; // the ones that are true
};

class Engine {
public:
    Engine(const aiger& model, const Stop& stop, bool thorough) : model_(model), stop_(stop), thorough_(thorough) { load(); }
    Answer run();

private:
    // Bad cubes to block in a frame before trying whether the property is inductive there. Clauses learned from a few of
    // them help later frames to converge.
    static constexpr std::size_t patience = 8;
    // States to block, in order to drop more literals from one cube.
    static constexpr std::size_t blocked_states = 3;

    const aiger& model_;
    const Stop& stop_;
    const bool thorough_;
    Gates gates_;
    std::vector<Latch> latches_;       // the ones that matter
    std::vector<std::size_t> inputs_;  // by variable: 1 + the index of the input in the AIGER file, or 0
    std::vector<std::size_t> latch_;   // by variable: 1 + the index in latches_, or 0
    Lit legal_ = yes;                  // the constraints hold
    Lit bad_ = no;                     // a bad state, and the constraints hold
    bool startable_ = true;            // some initial state may satisfy the constraints

    // F_0 are the initial states. A clause in frames_[k] holds in F_0, ..., F_k, and solvers_[k] has those of F_k.
    std::vector<std::vector<Clause>> frames_{1};
    std::vector<std::unique_ptr<ConeSolver>> solvers_;
    // The property was shown to be inductive in the frames up to here, and need not follow from their clauses.
    std::size_t inductive_level_ = 0;

    // For property_is_inductive: the gates and, on top of them, a bad state in the next cycle.
    std::optional<Gates> two_cycles_;
    Lit bad_next_ = no;
    std::uint64_t induction_limit_ = 20000; // conflicts
    std::optional<bool> inductive_;         // without the clauses of any frame

    Cube core_; // after relative_induction: the part of the cube that was needed
    float activity_step_ = 1;

    // Used by lift, by variable: 0, 1 or 2 for unknown, and the gates that depend on it.
    std::vector<unsigned char> ternary_;
    std::vector<std::vector<unsigned>> fanout_;

    void load();
    Latch& latch_of(Lit lit) { return latches_[latch_.at(lit >> 1) - 1]; }
    Lit next(Lit lit) { return latch_of(lit).next ^ (lit & 1); }

    ConeSolver& solver(std::size_t level);
    void add_clause(std::size_t level, Lits);
    bool is_blocked(const Cube&, std::size_t level) const;
    bool is_initial(const Cube&);
    Cube state(const ConeSolver&) const;
    Step lift(const ConeSolver&, const Cube& state, Lits targets);
    bool relative_induction(std::size_t level, const Cube&);
    std::size_t block_cube(std::size_t level, Cube);
    bool down(std::size_t level, Cube&, std::size_t& states);
    Cube generalize(std::size_t level, Cube, std::size_t states);
    std::optional<bool> property_is_inductive(std::size_t level);
    std::optional<Answer> block(std::size_t level);
    bool propagate();
    Answer proof();
    Answer counterexample(const std::vector<Step>&) const;
};

// Read the part of the model that the bad states and the constraints depend on, in any cycle.
void Engine::load() {
    constexpr Lit none = std::numeric_limits<Lit>::max();
    std::vector<Lit> value(std::size_t(model_.maxvar) + 1, none);
    value[0] = no;
    // By variable: 1 + the index of its latch or gate.
    std::vector<unsigned> latch(value.size()), gate(value.size()), input(value.size());
    for (unsigned i = 0; i < model_.num_latches; ++i) latch.at(model_.latches[i].lit >> 1) = i + 1;
    for (unsigned i = 0; i < model_.num_ands; ++i) gate.at(model_.ands[i].lhs >> 1) = i + 1;
    for (unsigned i = 0; i < model_.num_inputs; ++i) input.at(model_.inputs[i].lit >> 1) = i + 1;
    const auto known = [&](unsigned lit) { return value.at(lit >> 1) != none; };
    const auto of = [&](unsigned lit) { return value.at(lit >> 1) ^ (lit & 1); };
    const auto leaf = [&](unsigned variable) {
        const auto lit = value[variable] = gates_.leaf();
        latch_.resize(gates_.size());
        inputs_.resize(gates_.size());
        inputs_.back() = input[variable];
        if (!latch[variable]) return;
        const auto& source = model_.latches[latch[variable] - 1];
        const auto reset = source.reset <= 1 ? std::optional<bool>(source.reset == 1) : std::nullopt;
        latches_.push_back({lit, no, reset, {}, latch[variable] - 1});
        latch_.back() = latches_.size();
    };
    const auto read = [&](unsigned root) {
        for (Lits stack{root >> 1}; !stack.empty();) {
            const auto variable = stack.back();
            if (value.at(variable) != none) {
                stack.pop_back();
            } else if (!gate[variable]) {
                leaf(variable);
                stack.pop_back();
            } else if (const auto& source = model_.ands[gate[variable] - 1]; known(source.rhs0) && known(source.rhs1)) {
                value[variable] = gates_.land(of(source.rhs0), of(source.rhs1));
                stack.pop_back();
            } else
                for (const auto lit : {source.rhs0, source.rhs1}) if (!known(lit)) stack.push_back(lit >> 1);
        }
        return of(root);
    };
    for (unsigned i = 0; i < model_.num_constraints; ++i) legal_ = gates_.land(legal_, read(model_.constraints[i].lit));
    for (const auto lit : bad_states(model_)) bad_ = gates_.land(bad_ ^ 1, read(lit) ^ 1) ^ 1;
    bad_ = gates_.land(legal_, bad_);
    for (std::size_t i = 0; i < latches_.size(); ++i) {
        const auto next = read(model_.latches[latches_[i].index].next); // may add latches
        latches_[i].next = next;
    }
    latch_.resize(gates_.size());
    inputs_.resize(gates_.size());

    ConeSolver initial(gates_, stop_);
    for (const auto& l : latches_) if (l.reset) initial.add({l.now ^ Lit(!*l.reset)});
    initial.add({legal_});
    startable_ = !initial.contradictory();
    if (startable_) for (auto& l : latches_) l.start = l.reset ? l.reset : initial.fixed(l.now);
}

ConeSolver& Engine::solver(std::size_t level) {
    if (solvers_.size() <= level) solvers_.resize(level + 1);
    auto& found = solvers_[level];
    if (!found) {
        found = std::make_unique<ConeSolver>(gates_, stop_);
        found->add({legal_});
        if (level == 0) for (const auto& latch : latches_) if (latch.start) found->add({latch.now ^ Lit(!*latch.start)});
        if (level > 0 && level <= inductive_level_) found->add({bad_ ^ 1});
        for (std::size_t j = level; j < frames_.size(); ++j)
            for (const auto& clause : frames_[j]) found->add(clause.lits);
    }
    return *found;
}

void Engine::add_clause(std::size_t level, Lits lits) {
    Clause clause(std::move(lits));
    for (auto j = level; j < frames_.size(); ++j)
        for (const auto& other : frames_[j]) if (other.subsumes(clause)) return;
    // The solvers keep the clauses that this one makes redundant.
    for (std::size_t j = 0; j <= level; ++j) {
        auto& others = frames_[j];
        others.erase(std::remove_if(others.begin(), others.end(), [&](const Clause& c) { return clause.subsumes(c); }),
                     others.end());
    }
    for (std::size_t j = 0; j <= level && j < solvers_.size(); ++j) if (solvers_[j]) solvers_[j]->add(clause.lits);
    frames_[level].push_back(std::move(clause));
}

bool Engine::is_blocked(const Cube& cube, std::size_t level) const {
    const Clause clause(negation(cube));
    for (auto j = level; j < frames_.size(); ++j)
        for (const auto& other : frames_[j]) if (other.subsumes(clause)) return true;
    return false;
}

// Whether a state of the cube has the start value of each latch. This covers all initial states that satisfy the
// constraints. It may cover others, but not in a cube of lift: each state of that one satisfies the constraints.
bool Engine::is_initial(const Cube& cube) {
    return std::none_of(cube.begin(), cube.end(), [&](Lit lit) { return latch_of(lit).start == bool(lit & 1); });
}

// The latches in the assignment of a solver, without the irrelevant ones.
Cube Engine::state(const ConeSolver& solver) const {
    Cube cube;
    for (const auto& latch : latches_)
        if (const auto value = solver.value(latch.now)) cube.push_back(latch.now ^ Lit(!*value));
    return cube;
}

// Drop the latches from a state on which the targets and the constraints do not depend, given the inputs in the assignment
// of the solver. This is decided by simulation with the values 0, 1 and unknown: a literal is only true there if it is
// true for all values. The constraints are among the targets, so no state of the cube violates them.
Step Engine::lift(const ConeSolver& solver, const Cube& state, Lits targets) {
    constexpr unsigned char unknown = 2;
    targets.push_back(legal_);
    auto cone = gates_.cone(targets);
    std::sort(cone.begin(), cone.end());
    const auto value = [this](Lit lit) {
        const auto found = ternary_[lit >> 1];
        return found == unknown ? found : static_cast<unsigned char>(found ^ (lit & 1));
    };
    const auto evaluate = [&](unsigned gate) {
        const auto a = value(gates_[gate].first), b = value(gates_[gate].second);
        return a == 0 || b == 0 ? static_cast<unsigned char>(0) : std::max(a, b);
    };
    ternary_.resize(gates_.size());
    fanout_.resize(gates_.size());
    Step result;
    for (const auto v : cone) {
        fanout_[v].clear();
        if (gates_.is_gate(v)) {
            for (const auto input : {gates_[v].first, gates_[v].second}) fanout_[input >> 1].push_back(v);
            ternary_[v] = evaluate(v);
        } else {
            const auto found = solver.value(2 * v);
            ternary_[v] = found ? static_cast<unsigned char>(*found) : unknown;
            if (inputs_[v] && found == true) result.inputs.push_back(2 * v);
        }
    }
    const auto hold = [&] { return std::all_of(targets.begin(), targets.end(), [&](Lit lit) { return value(lit) == 1; }); };
    if (!hold()) throw std::logic_error("IC3: the assignment does not satisfy its query");
    std::vector<std::pair<unsigned, unsigned char>> changed;
    for (const auto lit : state) {
        if (!std::binary_search(cone.begin(), cone.end(), lit >> 1)) continue;
        changed.assign(1, {lit >> 1, ternary_[lit >> 1]});
        ternary_[lit >> 1] = unknown;
        for (std::size_t i = 0; i < changed.size(); ++i)
            for (const auto gate : fanout_[changed[i].first])
                if (ternary_[gate] != unknown && evaluate(gate) == unknown) {
                    changed.emplace_back(gate, ternary_[gate]);
                    ternary_[gate] = unknown;
                }
        if (hold()) continue;
        for (const auto& [variable, old] : changed) ternary_[variable] = old;
        result.cube.push_back(lit);
    }
    return result;
}

// Whether no step leads from a state of the frame outside the cube into the cube. If so, core_ is a part of the cube for
// which this holds, too, and like the cube it has no initial state. Otherwise, the solver has such a step.
bool Engine::relative_induction(std::size_t level, const Cube& cube) {
    Lits after;
    for (const auto lit : cube) after.push_back(next(lit));
    const auto never = std::find(after.begin(), after.end(), no);
    if (never != after.end()) core_ = {cube[never - after.begin()]};
    else {
        auto& frame = solver(level);
        if (frame.solve(after, negation(cube))) return false;
        core_.clear();
        for (std::size_t i = 0; i < cube.size(); ++i) if (frame.failed(after[i])) core_.push_back(cube[i]);
        if (core_.empty()) core_ = cube;
    }
    if (is_initial(core_))
        core_.push_back(*std::find_if(cube.begin(), cube.end(), [&](Lit lit) { return latch_of(lit).start == bool(lit & 1); }));
    return true;
}

// Block a cube that no step from F_{level - 1} leads to, in this frame and in those after it for which this is so, too.
// Returns the last one.
std::size_t Engine::block_cube(std::size_t level, Cube cube) {
    for (; level + 1 < frames_.size() && relative_induction(level, cube); ++level) cube = core_;
    add_clause(level, negation(std::move(cube)));
    return level;
}

// Replace the cube by the core if it is relatively inductive. If a state of the frame prevents this, then try to block that
// state, a counterexample to generalization (Hassan, Bradley, Somenzi, FMCAD 2013).
bool Engine::down(std::size_t level, Cube& cube, std::size_t& states) {
    if (is_initial(cube)) return false;
    while (!relative_induction(level, cube)) {
        const auto reason = state(solver(level));
        // It is unreachable in F_level if it is so from F_{level - 1}.
        if (states > 0 && level > 0 && !is_initial(reason) && relative_induction(level - 1, reason)) {
            --states;
            block_cube(level, generalize(level - 1, core_, 0));
            continue;
        }
        if (!thorough_) return false;
        // Try a larger cube that has this state, too.
        const std::set<Lit> held(reason.begin(), reason.end());
        cube.erase(std::remove_if(cube.begin(), cube.end(), [&](Lit lit) { return !held.count(lit); }), cube.end());
        if (is_initial(cube)) return false;
        states = blocked_states;
    }
    cube = core_;
    return true;
}

// Drop literals from a cube that is relatively inductive, the least active ones first.
Cube Engine::generalize(std::size_t level, Cube cube, std::size_t states) {
    std::sort(cube.begin(), cube.end(), [&](Lit a, Lit b) { return latch_of(a).activity < latch_of(b).activity; });
    for (std::size_t i = 0; cube.size() > 1 && i < cube.size();) {
        auto smaller = cube;
        smaller.erase(smaller.begin() + static_cast<std::ptrdiff_t>(i));
        if (down(level, smaller, states)) cube = std::move(smaller);
        else ++i;
    }
    for (const auto lit : cube) latch_of(lit).activity += activity_step_;
    activity_step_ /= 0.95f;
    if (activity_step_ > 1e20f) {
        for (auto& latch : latches_) latch.activity /= activity_step_;
        activity_step_ = 1;
    }
    return cube;
}

// Whether the property holds after a step from a state of F_level that satisfies it. Then it holds in the next frame, even
// if the clauses there do not say so: a relation such as a <= b has no short CNF over the latches, and blocking the bad
// states one cube at a time takes exponentially many clauses. There is no answer after a number of conflicts, which then
// doubles, as the number of bad cubes before the next attempt does.
std::optional<bool> Engine::property_is_inductive(std::size_t level) {
    if (!two_cycles_) {
        two_cycles_ = gates_;
        auto cone = gates_.cone({bad_});
        std::sort(cone.begin(), cone.end());
        std::vector<Lit> after(gates_.size(), no);
        const auto of = [&](Lit lit) { return after[lit >> 1] ^ (lit & 1); };
        for (const auto v : cone)
            after[v] = gates_.is_gate(v) ? two_cycles_->land(of(gates_[v].first), of(gates_[v].second))
                       : latch_[v]       ? next(2 * v)
                                         : two_cycles_->leaf();
        bad_next_ = of(bad_);
    }
    ConeSolver step(*two_cycles_, stop_);
    step.add({legal_});
    step.add({bad_ ^ 1});
    step.add({bad_next_});
    for (auto j = level; j < frames_.size(); ++j) for (const auto& clause : frames_[j]) step.add(clause.lits);
    if (level == 0) for (const auto& latch : latches_) if (latch.start) step.add({latch.now ^ Lit(!*latch.start)});
    const auto violated = step.solve_within(induction_limit_);
    if (!violated) {
        induction_limit_ *= 2;
        return std::nullopt;
    }
    return !*violated;
}

// Block all bad states in the last frame. Returns an answer if there is one already.
std::optional<Answer> Engine::block(std::size_t last) {
    struct Obligation {
        Cube cube;
        std::size_t level, step; // step: in the list below
        bool operator>(const Obligation& other) const { return level > other.level; }
    };
    struct Link {
        Step step;
        std::size_t next; // the step after this one
    };
    constexpr auto none = std::numeric_limits<std::size_t>::max();
    std::priority_queue<Obligation, std::vector<Obligation>, std::greater<>> open;
    std::vector<Link> steps;
    const auto oblige = [&](Step step, std::size_t level, std::size_t next) {
        open.push({step.cube, level, steps.size()});
        steps.push_back({std::move(step), next});
    };
    for (std::size_t found = 0;; ++found) {
        // Avoid many bad cubes: try induction, and again whenever their number has doubled.
        if (found >= patience && (found & (found - 1)) == 0) {
            if (inductive_ != false) {
                inductive_ = property_is_inductive(frames_.size());
                if (inductive_ == true) {
                    for (auto& frame : frames_) frame.clear(); // no invariant is needed
                    inductive_level_ = last;
                    return proof();
                }
            }
            if (property_is_inductive(last - 1) == true) {
                for (std::size_t j = 1; j <= last && j < solvers_.size(); ++j) if (solvers_[j]) solvers_[j]->add({bad_ ^ 1});
                inductive_level_ = last;
                return std::nullopt;
            }
        }
        auto& frame = solver(last);
        if (!frame.solve({bad_})) return std::nullopt;
        steps.clear();
        oblige(lift(frame, state(frame), {bad_}), last, none);
        while (!open.empty()) {
            const auto [cube, level, step] = open.top();
            open.pop();
            if (is_blocked(cube, level)) continue;
            if (is_initial(cube)) {
                std::vector<Step> run;
                for (auto i = step; i != none; i = steps[i].next) run.push_back(steps[i].step);
                return counterexample(run);
            }
            if (level == 0) add_clause(0, negation(cube));
            else if (relative_induction(level - 1, cube)) {
                const auto reached = block_cube(level, generalize(level - 1, core_, blocked_states));
                if (reached < last) open.push({cube, reached + 1, step});
            } else {
                auto& before = solver(level - 1);
                Lits after;
                for (const auto lit : cube) after.push_back(next(lit));
                open.push({cube, level, step});
                oblige(lift(before, state(before), std::move(after)), level - 1, step);
            }
        }
    }
}

// Move each clause to the next frame if it holds there. Returns true if two frames are equal: they are an invariant.
bool Engine::propagate() {
    for (std::size_t level = 1; level + 1 < frames_.size(); ++level) {
        auto& frame = solver(level);
        std::vector<Clause> kept;
        for (auto& clause : frames_[level]) {
            Lits after;
            for (const auto lit : clause.lits) after.push_back(next(lit ^ 1));
            if (std::find(after.begin(), after.end(), no) == after.end() && frame.solve(after)) {
                kept.push_back(std::move(clause));
                continue;
            }
            if (level + 1 < solvers_.size() && solvers_[level + 1]) solvers_[level + 1]->add(clause.lits);
            frames_[level + 1].push_back(std::move(clause));
        }
        frames_[level] = std::move(kept);
        if (frames_[level].empty()) return true;
    }
    return false;
}

Answer Engine::proof() {
    const auto invariant = new_circuit();
    const Builder to{invariant.get()};
    for (unsigned i = 0; i < model_.num_latches; ++i) to.input();
    // If the last frame needs the property, then so does the invariant.
    bool alone = bad_ == no || inductive_level_ + 1 != frames_.size();
    std::size_t level = 1;
    while (level < frames_.size() && !frames_[level].empty()) ++level;
    for (; level < frames_.size(); ++level)
        for (const auto& clause : frames_[level]) {
            Lits cube;
            bool initial = false;
            for (const auto lit : clause.lits) {
                const auto& latch = latch_of(lit);
                cube.push_back(invariant->inputs[latch.index].lit ^ (lit & 1) ^ 1);
                initial |= latch.reset == !(lit & 1);
            }
            alone &= initial; // else only the constraints make it true in the first cycle
            ::aiger_add_output(invariant.get(), to.all(cube) ^ 1, nullptr);
        }
    if (!startable_) {
        ::aiger_add_output(invariant.get(), 0, nullptr);
        alone = false;
    } else if (invariant->num_outputs == 0) ::aiger_add_output(invariant.get(), 1, nullptr);
    return Safe{alone ? invariant : strengthen(model_, *invariant)};
}

Answer Engine::counterexample(const std::vector<Step>& steps) const {
    Unsafe run;
    for (unsigned i = 0; i < model_.num_latches; ++i) run.state.push_back(model_.latches[i].reset == 1);
    for (const auto lit : steps.front().cube) run.state[latches_[latch_[lit >> 1] - 1].index] = !(lit & 1);
    for (const auto& step : steps) {
        run.inputs.emplace_back(model_.num_inputs);
        for (const auto lit : step.inputs) run.inputs.back()[inputs_[lit >> 1] - 1] = true;
    }
    if (!replay(model_, run)) throw std::logic_error("IC3: the counterexample is not a run to a bad state");
    return run;
}

Answer Engine::run() {
    if (bad_ == no || !startable_) return proof();
    auto& initial = solver(0);
    if (initial.solve({bad_})) return counterexample({lift(initial, state(initial), {bad_})});
    initial.add({bad_ ^ 1});
    while (true) {
        frames_.emplace_back();
        if (auto answer = block(frames_.size() - 1)) return std::move(*answer);
        if (propagate()) return proof();
    }
}

} // namespace

Answer check(const aiger& model, const Stop& stop, bool thorough) {
    try {
        return Engine(model, stop, thorough).run();
    } catch (const Stopped&) {
        return Unknown{"stopped"};
    } catch (const IctMinisat::OutOfMemoryException&) {
        throw std::bad_alloc();
    }
}

} // namespace crisp::ic3
