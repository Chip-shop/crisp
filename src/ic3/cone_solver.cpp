#include "cone_solver.hpp"

#include <minisat/core/Solver.h>

#include <algorithm>
#include <stdexcept>

namespace crisp::ic3 {
namespace {
using Literals = IctMinisat::vec<IctMinisat::Lit>;

// Most queries are easy. Decisions on gates are essential for hard ones, such as a comparison of sums, but slow the easy
// ones down, so they start after this number of conflicts.
constexpr std::int64_t easy = 20;

std::optional<bool> known(IctMinisat::lbool value) {
    if (value == IctMinisat::l_Undef) return std::nullopt;
    return value == IctMinisat::l_True;
}

// The Luby sequence: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 ...
int luby(unsigned i) {
    for (++i;;) {
        unsigned size = 1;
        while (size < i) size = 2 * size + 1;
        if (size == i) return static_cast<int>((size + 1) / 2);
        i -= size / 2;
    }
}
} // namespace

// MiniSat's own loop can only be interrupted by a flag that is not atomic. This one asks before each restart.
class ConeSolver::Solver : public IctMinisat::Solver {
public:
    explicit Solver(const Stop& stop) : stop_(stop) {}

    // Nothing if there were more than `limit' conflicts.
    std::optional<bool> search_within(const Literals& assumed, std::int64_t limit = -1) {
        assumed.copyTo(assumptions);
        model.clear();
        conflict.clear();
        if (!ok) return false;
        ++solves;
        max_learnts = std::max<double>(nClauses() * learntsize_factor, min_learnts_lim);
        learntsize_adjust_confl = learntsize_adjust_start_confl;
        learntsize_adjust_cnt = static_cast<int>(learntsize_adjust_confl);
        if (limit < 0) budgetOff();
        else setConfBudget(limit);
        std::optional<bool> answer;
        for (unsigned restarts = 0; !answer && withinBudget(); ++restarts) {
            if (stop_ && stop_()) throw Stopped{};
            answer = known(search(luby(restarts) * restart_first));
        }
        if (answer == true) {
            model.growTo(nVars());
            for (int i = 0; i < nVars(); ++i) model[i] = value(i);
        } else if (answer == false && conflict.size() == 0) ok = false;
        cancelUntil(0);
        return answer;
    }

private:
    const Stop& stop_;
};

ConeSolver::ConeSolver(const Gates& gates, const Stop& stop)
    : gates_(gates), solver_(std::make_unique<Solver>(stop)), variables_(gates.size(), -1), always_(gates.size()) {}
ConeSolver::~ConeSolver() = default;

int ConeSolver::literal(Lit lit) const {
    const auto variable = variables_[lit >> 1];
    if (variable < 0) throw std::logic_error("a query about a variable that is not loaded");
    return 2 * variable + int(lit & 1);
}

// Tautologies are skipped, and false literals dropped. `extra' is a literal of the solver.
void ConeSolver::add_loaded(const Lits& clause, std::optional<int> extra) {
    Literals literals;
    if (extra) literals.push(IctMinisat::toLit(*extra));
    for (const auto lit : clause) {
        if (lit == yes) return;
        if (lit != no) literals.push(IctMinisat::toLit(literal(lit)));
    }
    solver_->addClause_(literals);
}

const std::vector<unsigned>& ConeSolver::load(const Lits& roots) {
    const auto& cone = gates_.cone(roots);
    fresh_.clear();
    for (const auto v : cone)
        if (variables_[v] < 0) {
            variables_[v] = solver_->newVar(IctMinisat::l_Undef, false);
            fresh_.push_back(v);
        }
    for (const auto v : fresh_) {
        if (!gates_.is_gate(v)) continue;
        const auto [a, b] = gates_[v];
        const Lit gate = 2 * v;
        add_loaded({gate ^ 1, a});
        add_loaded({gate ^ 1, b});
        add_loaded({gate, a ^ 1, b ^ 1});
    }
    return cone;
}

void ConeSolver::decide(const std::vector<unsigned>& variables, bool gates, bool decide) {
    for (const auto v : variables)
        if (!always_[v] && gates_.is_gate(v) == gates) solver_->setDecisionVar(variables_[v], decide);
}

void ConeSolver::add(const Lits& clause) {
    for (const auto v : load(clause)) {
        if (always_[v]) continue;
        if (gates_.is_gate(v)) clause_gates_.push_back(v);
        else {
            always_[v] = true;
            solver_->setDecisionVar(variables_[v], true);
        }
    }
    add_loaded(clause);
}

bool ConeSolver::solve(const Lits& assumptions, const Lits& clause) {
    auto roots = assumptions;
    roots.insert(roots.end(), clause.begin(), clause.end());
    const auto& cone = load(roots);
    Literals assumed;
    std::optional<int> active; // the literal that switches `clause' on
    if (!clause.empty()) {
        active = 2 * solver_->newVar(IctMinisat::l_Undef, false);
        add_loaded(clause, *active ^ 1);
        assumed.push(IctMinisat::toLit(*active));
    }
    for (const auto lit : assumptions) {
        if (lit == no) throw std::logic_error("a query with a false assumption");
        if (lit != yes) assumed.push(IctMinisat::toLit(literal(lit)));
    }
    // The leaves below the query and the clauses determine whether these are satisfied, whatever the others are.
    decide(cone, false, true);
    auto answer = solver_->search_within(assumed, easy);
    if (!answer) {
        decide(cone, true, true);
        decide(clause_gates_, true, true);
        answer = solver_->search_within(assumed);
        decide(cone, true, false);
        decide(clause_gates_, true, false);
    }
    decide(cone, false, false);
    if (active) solver_->releaseVar(IctMinisat::toLit(*active ^ 1)); // keeps the values and the conflict
    return answer.value();
}

std::optional<bool> ConeSolver::solve_within(std::uint64_t conflicts) {
    for (int v = 0; v < solver_->nVars(); ++v) solver_->setDecisionVar(v, true);
    return solver_->search_within({}, static_cast<std::int64_t>(conflicts));
}

std::optional<bool> ConeSolver::value(Lit lit) const {
    if (lit <= yes) return lit == yes;
    const auto variable = variables_[lit >> 1];
    const auto found = variable < 0 || variable >= solver_->model.size() ? std::nullopt : known(solver_->modelValue(variable));
    return found ? std::optional(*found != bool(lit & 1)) : std::nullopt;
}

bool ConeSolver::failed(Lit assumption) const {
    return assumption > yes && solver_->conflict.has(IctMinisat::toLit(literal(assumption) ^ 1));
}

std::optional<bool> ConeSolver::fixed(Lit lit) const {
    if (lit <= yes) return lit == yes;
    const auto variable = variables_[lit >> 1];
    return variable < 0 ? std::nullopt : known(solver_->value(IctMinisat::toLit(literal(lit))));
}

bool ConeSolver::contradictory() const { return !solver_->okay(); }

} // namespace crisp::ic3
