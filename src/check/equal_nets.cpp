#include "equal_nets.hpp"

#include "ic3/cone_solver.hpp"

#include <minisat/core/Solver.h>
#include <solvers/sat/satcheck.h>

#include <cstdint>
#include <map>
#include <memory>
#include <new>
#include <random>
#include <utility>

extern "C" {
#include <aiger-1.9/aiger.h>
}

namespace crisp::check {
namespace {
using Stop = std::function<bool()>;
using Minisat::lbool; // for MiniSat's constants, which are macros

// MiniSat's own loop can only be interrupted by a flag that is not atomic. This one, otherwise the same, asks `stop' before
// each restart, and gives up if it says so.
class Search : public Minisat::Solver {
public:
    lbool solve(const Stop& stop) {
        model.clear();
        conflict.clear();
        if (!ok) return l_False;
        ++solves;
        max_learnts = nClauses() * learntsize_factor;
        learntsize_adjust_confl = learntsize_adjust_start_confl;
        learntsize_adjust_cnt = static_cast<int>(learntsize_adjust_confl);
        budgetOff();
        lbool answer = l_Undef;
        for (unsigned restarts = 0; answer == l_Undef && !stop(); ++restarts)
            answer = search(ic3::luby(restarts) * restart_first);
        if (answer == l_True) {
            model.growTo(nVars());
            for (int i = 0; i < nVars(); ++i) model[i] = value(i);
        } else if (answer == l_False && conflict.size() == 0) ok = false;
        cancelUntil(0);
        return answer;
    }
    using Minisat::Solver::assumptions;
};

class Solver : public satcheck_no_simplifiert {
public:
    Solver(message_handlert& messages, const Stop& stop) : satcheck_no_simplifiert(messages), stop_(stop) {
        solver = std::make_unique<Search>();
    }

protected:
    resultt do_prop_solve(const bvt& assumed) override {
        add_variables();
        auto& search = static_cast<Search&>(*solver);
        search.assumptions.clear();
        for (const auto lit : assumed) search.assumptions.push(Minisat::mkLit(lit.var_no(), lit.sign()));
        try {
            const auto answer = search.solve(stop_);
            return answer == l_True ? resultt::P_SATISFIABLE : answer == l_False ? resultt::P_UNSATISFIABLE : resultt::P_ERROR;
        } catch (const Minisat::OutOfMemoryException&) {
            throw std::bad_alloc();
        }
    }

private:
    const Stop& stop_;
};

class Classes {
public:
    Classes(const aiger& aig, const std::vector<unsigned>& now, message_handlert& messages, const Stop& stop)
        : aig_(aig), now_(now), messages_(messages), stop_(stop), equal_(aig.maxvar + 1), high_(aig.maxvar + 1) {}

    // Candidates from random runs, then all counterexamples: first those in the initial states, then those to induction.
    bool find() {
        simulate();
        if (!refine(false)) return false;
        for (bool changed = true; changed;) {
            const auto before = equal_;
            if (!refine(true)) return false;
            changed = equal_ != before;
        }
        return true;
    }

    std::vector<unsigned> result() const {
        std::vector<unsigned> literals(equal_.size());
        for (unsigned v = 0; v < equal_.size(); ++v) literals[v] = 2 * equal_[v] + (high_[v] != high_[equal_[v]]);
        return literals;
    }

private:
    const aiger& aig_;
    const std::vector<unsigned>& now_;
    message_handlert& messages_;
    const Stop& stop_;
    std::vector<unsigned> equal_; // the first variable of the class
    std::vector<bool> high_;      // in one run, which gives the variables of a class their relative sign

    // Split the classes: variables with different keys differ.
    template <typename Key> void split(const Key& key) {
        std::map<std::pair<unsigned, decltype(key(0))>, unsigned> first;
        for (unsigned v = 0; v < equal_.size(); ++v) equal_[v] = first.try_emplace({equal_[v], key(v)}, v).first->second;
    }

    void simulate() {
        constexpr std::size_t words = 16, cycles = 32;
        using Word = std::uint64_t;
        std::mt19937_64 random(1);
        const auto size = aig_.maxvar + 1;
        std::vector<Word> value(size), next(aig_.num_latches), hash(size);
        for (std::size_t w = 0; w < words; ++w) {
            Word alive = ~Word{0};
            for (unsigned i = 0; i < aig_.num_latches; ++i) {
                const auto reset = aig_.latches[i].reset;
                next[i] = reset == 0 ? 0 : reset == 1 ? ~Word{0} : random();
            }
            const auto of = [&](unsigned lit) { return value[lit >> 1] ^ (lit & 1 ? ~Word{0} : 0); };
            for (std::size_t t = 0; t < cycles && alive; ++t) {
                for (unsigned i = 0; i < aig_.num_inputs; ++i) value[aig_.inputs[i].lit >> 1] = random();
                for (unsigned i = 0; i < aig_.num_latches; ++i) value[aig_.latches[i].lit >> 1] = next[i];
                for (unsigned i = 0; i < aig_.num_ands; ++i)
                    value[aig_.ands[i].lhs >> 1] = of(aig_.ands[i].rhs0) & of(aig_.ands[i].rhs1);
                for (const auto i : now_) alive &= of(aig_.constraints[i].lit);
                if (alive && !seen_) {
                    seen_ = true;
                    for (unsigned v = 0; v < size; ++v) high_[v] = value[v] & alive & -alive;
                }
                for (unsigned v = 0; v < size; ++v)
                    hash[v] = (hash[v] ^ ((high_[v] ? ~value[v] : value[v]) & alive)) * 0x9e3779b97f4a7c15u + (hash[v] >> 29);
                for (unsigned i = 0; i < aig_.num_constraints; ++i) alive &= of(aig_.constraints[i].lit);
                for (unsigned i = 0; i < aig_.num_latches; ++i) next[i] = of(aig_.latches[i].next);
            }
        }
        split([&](unsigned v) { return hash[v]; });
    }
    bool seen_ = false; // a run that satisfies the constraints: high_ is valid

    // One cycle of the circuit. With `merged', all variables of a class are equal.
    std::vector<literalt> cycle(Solver& solver, const std::vector<literalt>& latches, bool merged) const {
        std::vector<literalt> at(aig_.maxvar + 1, const_literal(false));
        const auto of = [&](unsigned lit) { return at[lit >> 1] ^ bool(lit & 1); };
        const auto shared = [&](unsigned v) { return at[equal_[v]] ^ (high_[v] != high_[equal_[v]]); };
        for (unsigned i = 0; i < aig_.num_inputs; ++i) {
            const auto v = aig_.inputs[i].lit >> 1;
            at[v] = merged && equal_[v] != v ? shared(v) : solver.new_variable();
        }
        for (unsigned i = 0; i < aig_.num_latches; ++i) {
            const auto v = aig_.latches[i].lit >> 1;
            at[v] = merged && equal_[v] != v ? shared(v) : latches[i];
        }
        for (unsigned i = 0; i < aig_.num_ands; ++i) {
            const auto v = aig_.ands[i].lhs >> 1;
            const auto a = of(aig_.ands[i].rhs0), b = of(aig_.ands[i].rhs1);
            if (!merged || equal_[v] == v) {
                at[v] = solver.land(a, b);
                continue;
            }
            const auto c = at[v] = shared(v);
            solver.lcnf(bvt{!c, a});
            solver.lcnf(bvt{!c, b});
            solver.lcnf(bvt{c, !a, !b});
        }
        return at;
    }

    // Split the classes until no cycle distinguishes two variables of a class: an initial one, or one after a cycle in
    // which the variables of each class were equal. False if `stop' ends the search.
    bool refine(bool step) {
        Solver solver(messages_, stop_);
        const auto of = [](const std::vector<literalt>& at, unsigned lit) { return at[lit >> 1] ^ bool(lit & 1); };
        std::vector<literalt> latches;
        const auto free = [&] {
            std::vector<literalt> values;
            for (unsigned i = 0; i < aig_.num_latches; ++i) values.push_back(solver.new_variable());
            return values;
        };
        if (step) {
            const auto before = cycle(solver, free(), true);
            for (unsigned i = 0; i < aig_.num_constraints; ++i) solver.l_set_to_true(of(before, aig_.constraints[i].lit));
            for (unsigned i = 0; i < aig_.num_latches; ++i) latches.push_back(of(before, aig_.latches[i].next));
        } else {
            latches = free();
            for (unsigned i = 0; i < aig_.num_latches; ++i)
                if (aig_.latches[i].reset < 2) latches[i] = const_literal(aig_.latches[i].reset);
        }
        const auto at = cycle(solver, latches, false);
        for (const auto i : now_) solver.l_set_to_true(of(at, aig_.constraints[i].lit));
        std::map<std::pair<unsigned, unsigned>, literalt> differ;
        for (;;) {
            bvt some;
            for (unsigned v = 0; v < equal_.size(); ++v) {
                if (equal_[v] == v) continue;
                const auto a = at[v] ^ high_[v], b = at[equal_[v]] ^ high_[equal_[v]];
                if (a == b) continue;
                auto [found, added] = differ.try_emplace({v, equal_[v]});
                if (added) found->second = solver.lxor(a, b);
                some.push_back(found->second);
            }
            const auto active = solver.new_variable();
            some.push_back(!active);
            solver.lcnf(some);
            if (stop_()) return false;
            const auto answer = solver.prop_solve({active});
            if (answer == propt::resultt::P_UNSATISFIABLE) return true;
            if (answer != propt::resultt::P_SATISFIABLE) return false;
            split([&](unsigned v) { return solver.l_get(at[v]).is_true() != high_[v]; });
            solver.lcnf(bvt{!active});
        }
    }
};
} // namespace

std::vector<unsigned> equal_nets(const aiger& aig, const std::vector<unsigned>& now, message_handlert& messages,
                                 const Stop& stop) {
    Classes classes(aig, now, messages, stop);
    if (!classes.find()) return {};
    auto literals = classes.result();
    for (unsigned v = 0; v < literals.size(); ++v)
        if (literals[v] != 2 * v) return literals;
    return {};
}
} // namespace crisp::check
