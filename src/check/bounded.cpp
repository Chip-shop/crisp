#include "vacuity.hpp"

#include <algorithm>
#include <stdexcept>

#include <ebmc/netlist.h>
#include <ebmc/property_checker.h>
#include <ebmc/ebmc_solver_factory.h>
#include <ebmc/solver_child_limit.h>
#include <solvers/sat/satcheck.h>
#include <trans-netlist/unwind_netlist.h>
#include <trans-word-level/lasso.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>

namespace crisp::check {
namespace {
using Property = ebmc_propertiest::propertyt;
using Batch = std::vector<Property*>;

// Like EBMC's BMC, only assertions still to be checked; a property the frontend marked unsupported
// keeps that status and has no obligations.
Batch active(ebmc_propertiest& assertions) {
    Batch batch;
    for (auto& p : assertions.properties)
        if (!p.is_assumption() && p.is_unknown()) batch.push_back(&p);
    return batch;
}

void word_checks(const cmdlinet& cmd, const transition_systemt& system, ebmc_propertiest& assertions,
                 Probes& probes, std::size_t bound, const AfterAssertions& after, const ExactResult& resolved,
                 message_handlert& messages) {
    const namespacet ns(system.symbol_table);
    const auto frames = bound + 1;
    auto container = ebmc_solver_factory(cmd)(ns, messages);
    auto& solver = container.decision_procedure();
    unwind(system.trans_expr, messages, solver, frames, ns);

    bool lasso = false;
    auto encode = [&](Property& p, bool probe) {
        if (p.is_failure() || p.is_unsupported()) return;
        if (!bmc_supports_property(p.normalized_expr)) {
            p.failure("property not supported by BMC engine");
            return;
        }
        if (!bmc_exact_aborts(p.normalized_expr)) {
            p.unsupported("abort operand completion is not supported");
            return;
        }
        const auto obligations = property(p.normalized_expr, !p.is_exists_path(), messages, frames);
        if (uses_lasso_symbol(obligations)) {
            if (probe) {
                p.failure("antecedent has no finite match encoding");
                return;
            }
            lasso = true;
        }
        for (const auto& op : obligations)
            if (!probe || !op.is_true()) p.timeframe_handles.push_back(solver.handle(op));
        if (p.is_assumption()) solver.set_to_true(conjunction(p.timeframe_handles));
    };
    for (auto& p : assertions.properties)
        if (!p.is_disabled()) encode(p, false);
    // The native SAT solver may eliminate unused variables on its first call.
    // Yices can add the cover handles after the primary query.
    const bool defer_probes = cmd.isset("yices");
    if (!defer_probes)
        for (auto& entry : probes) encode(entry.second, true);
    if (lasso) lasso_constraints(solver, frames, ns, system.main_symbol->name);

    // Like EBMC's batched BMC, one model can refute several properties. The
    // disjunction is a solve assumption: no assertion or prior batch's UNSAT
    // blocking clause becomes a permanent constraint on the next query.
    auto solve = [&](Batch batch, bool write_traces) {
        while (!batch.empty()) {
            exprt::operandst violations;
            for (const auto p : batch)
                for (const auto& handle : p->timeframe_handles) violations.push_back(not_exprt{handle});
            const auto result = (solver_child_limitt{}, solver(disjunction(violations)));
            if (result != decision_proceduret::resultt::D_SATISFIABLE) {
                const bool memory = solver_out_of_memory(solver);
                for (auto p : batch) {
                    if (result == decision_proceduret::resultt::D_UNSATISFIABLE) p->proved_with_bound(bound);
                    else if (memory) {
                        messaget(messages).status() << p->name << ": solver ran out of memory" << messaget::eom;
                        p->inconclusive();
                    } else p->failure("BMC solver error");
                    if (!write_traces) resolved(*p);
                }
                break;
            }
            const auto previous = batch.size();
            batch.erase(std::remove_if(batch.begin(), batch.end(), [&](Property* p) {
                for (const auto& handle : p->timeframe_handles) {
                    if (!solver.get(handle).is_false()) continue;
                    p->refuted();
                    if (write_traces)
                        p->witness_trace = compute_trans_trace(p->timeframe_handles, solver, frames, ns,
                                                               system.main_symbol->name, system.slot_trace);
                    else resolved(*p);
                    return true;
                }
                return false;
            }), batch.end());
            if (batch.size() == previous) throw std::runtime_error("BMC model did not identify a violated property");
        }
    };

    solve(active(assertions), true);
    // Check narrower matching windows first. This keeps a long SAT search for
    // a single-sample predicate from delaying an already decidable sequence.
    // Each group shares the original unwind and reports every answer as it arrives.
    std::map<std::size_t, Batch> windows;
    for (const auto& id : after(assertions)) {
        auto& probe = probes.at(id);
        if (defer_probes) encode(probe, true);
        if (probe.is_failure()) resolved(probe);
        else windows[probe.timeframe_handles.size()].push_back(&probe);
    }
    for (auto& entry : windows) solve(std::move(entry.second), false);
}

void bit_checks(const cmdlinet& cmd, transition_systemt& system, ebmc_propertiest& assertions,
                Probes& probes, std::size_t bound, const AfterAssertions& after, const ExactResult& resolved,
                message_handlert& messages) {
    auto encoded = assertions;
    // EBMC's property checker sets frontend-unsupported properties aside before any engine; the netlist skips disabled ones.
    for (auto& p : encoded.properties)
        if (p.is_unsupported()) p.disable();
    for (const auto& entry : probes) encoded.properties.push_back(entry.second);
    const auto netlist = make_netlist(system, encoded, cmd, messages);
    satcheck_no_simplifiert solver(messages);
    const bmc_mapt frames(netlist, bound + 1, solver);
    messaget message(messages);
    unwind(netlist, frames, message, solver);
    const namespacet ns(system.symbol_table);
    // make_netlist instruments $past in the combined batch.
    auto item = encoded.properties.begin();
    auto encode = [&](Property& p) {
        p.normalized_expr = (item++)->normalized_expr;
        compile_bounded_netlist_property(cmd, p, netlist, frames, bound, ns, solver, messages);
    };
    for (auto& p : assertions.properties) encode(p);
    for (auto& entry : probes) encode(entry.second);

    for (auto& p : assertions.properties)
        solve_bounded_netlist_property(cmd, p, frames, bound, ns, solver, messages);
    for (const auto& id : after(assertions)) {
        auto& probe = probes.at(id);
        solve_bounded_netlist_property(cmd, probe, frames, bound, ns, solver, messages, false);
        resolved(probe);
    }
}
} // namespace

void bounded_checks(const cmdlinet& cmd, transition_systemt& system, ebmc_propertiest& assertions,
                    Probes& probes, std::size_t bound, const AfterAssertions& after, const ExactResult& resolved,
                    message_handlert& messages) {
    // An assumption that cannot be encoded would leave refutations unconstrained.
    for (const auto& p : assertions.properties)
        if (p.is_assumption() && (p.is_unsupported() || p.is_failure()))
            throw std::runtime_error(id2string(p.name) + ": " + p.status_as_string());
    if (cmd.isset("aig")) bit_checks(cmd, system, assertions, probes, bound, after, resolved, messages);
    else word_checks(cmd, system, assertions, probes, bound, after, resolved, messages);
}
} // namespace crisp::check
