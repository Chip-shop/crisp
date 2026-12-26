#pragma once
// A SAT solver for queries about a small part of a circuit, as those of IC3 are. It has only the gates that some query
// has depended on, and decides only what the current query depends on. Inspired by GipSAT, the solver of rIC3.

#include "answer.hpp"
#include "gates.hpp"

#include <cstdint>
#include <memory>
#include <optional>

namespace crisp::ic3 {

// The Luby sequence, by which MiniSat restarts: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 ...
int luby(unsigned i);

// Thrown by a query if its Stop says so.
struct Stopped {};

class ConeSolver {
public:
    // Both have to outlive the solver.
    ConeSolver(const Gates&, const Stop&);
    ~ConeSolver();

    // Add a clause for all following queries.
    void add(const Lits& clause);

    // Whether some values satisfy the clauses, the assumptions and, unless it is empty, `clause'.
    bool solve(const Lits& assumptions, const Lits& clause = {});
    // Whether some values satisfy the clauses, with decisions on all variables; nothing after that many conflicts.
    std::optional<bool> solve_within(std::uint64_t conflicts);

    // The value of a literal after a query with the answer true. A latch or an input without one is irrelevant.
    std::optional<bool> value(Lit) const;
    // Whether the last query had the answer false because of this assumption, among others.
    bool failed(Lit assumption) const;
    // Whether the clauses alone fix this literal, as far as unit propagation can tell.
    std::optional<bool> fixed(Lit) const;
    bool contradictory() const;

private:
    class Solver;

    const Gates& gates_;
    std::unique_ptr<Solver> solver_;
    std::vector<int> variables_;         // of the solver, by variable of the circuit; -1 if it is not loaded
    std::vector<char> always_;           // the leaves below the clauses are always decided
    std::vector<unsigned> clause_gates_; // the gates below the clauses
    std::vector<unsigned> fresh_;        // used by load

    int literal(Lit) const; // of the solver
    void add_loaded(const Lits& clause, std::optional<int> extra = std::nullopt);
    const std::vector<unsigned>& load(const Lits& roots);
    void decide(const std::vector<unsigned>& variables, bool gates, bool decide);
};

} // namespace crisp::ic3
