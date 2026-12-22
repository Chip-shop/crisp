#pragma once

#include "front/front.hpp"

#include <chrono>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace crisp::check {

// Events travel over the task's pipe. Announce assertions before solving so
// their names survive a timeout or a failure in the engine.
struct Reporter {
    int fd;
    void send(std::size_t index, const char* status, const std::string& detail = {}) const;
};

using Deadline = std::chrono::steady_clock::time_point;

// lower runs veval's lowering (spec 25) instead of the engine. instances
// lists the elaborated instances an obligation's for PATTERN selects (spec 47).
enum class EngineRun { validate_reset, solve, solve_with_lasso, solve_primary, vacuity, lower, instances };

// The extra inputs of one obligation of a composed proof (spec 47).
struct ObligationInputs {
    std::vector<std::string> assume; // proved lemmas: these assertions become assumptions (rule 4)
    std::vector<std::string> cuts;   // nets to free, passed verbatim to EBMC's cutpoints (E47)
    std::string for_each;            // EngineRun::instances: the instance PATTERN, relative to the top
};

// Relaxed Slang can miss distinct clocks in sibling instances. Explicit
// off requires a common origin. Four-state and gate models check it themselves.
inline bool needs_clock_aliases(const front::Task& task) {
    return task.frontend.value == front::Frontend::slang && task.rtl_mode.value == front::RtlMode::relaxed &&
           task.multi_clock.value == front::MultiClock::off && !task.four_state.value && !task.clock_gate_contract;
}

// Spec 52: an EBMC session holding the elaborated design of a veval local
// check (its files, top, reset and undriven policy), opened once for the
// local checks that share them. Throws if the session cannot open.
struct Resident;
std::shared_ptr<Resident> open_resident(const front::Task&);

// Returns false when the task's undriven policy rejects the design. A solve
// run leaves out the assertions named in skip (veval decided them). With a
// resident session, the task's design comes from the session, and inject
// holds module items (clamps) for its top.
bool run_engine(const front::Task&, const std::filesystem::path& scratch, Reporter, EngineRun, Deadline,
                const std::set<std::string>& skip = {},
                const ObligationInputs& obligation = {}, Resident* resident = nullptr,
                const std::vector<std::string>& inject = {});

// Run a witness search in an interruptible process group. Each
// reported property number is a confirmed witness in a SAT model.
using Witness = std::function<void(std::size_t)>;
void run_shallow_bmc(Deadline, const std::function<void(const Witness&)>& search, const Witness& observed);

// The wildcards of properties PATTERN (spec 20).
using front::pattern_matches;

// The directories of PATH, searched as by execvp.
bool on_path(const std::string& program);

// The detail of a task the engine stopped before any check because the
// environment lacks a tool the task needs. Formatted like check_options.
std::string missing_spot_detail(const front::Task&, const std::string& assumption);

// One assertion that veval's lowering stated at an instance, and what its
// local check needs. The worker that lowers sends these to its parent.
struct VevalLanding {
    // A fact of the local environment that veval derived from the design.
    struct Premise {
        std::string shown;                // as the product's comment states it
        std::optional<front::Reset> reset; // holds in the initial state only
        std::string clamp;                // or a bound on an input, in every state
    };
    std::string property, instance;       // the source property and where it is checked
    std::size_t depth = 0;                // of the instance, below the top
    std::filesystem::path product;        // the generated specification
    std::string wrapper, label, clock;    // its module, the assertion and the sampling clock
    std::vector<Premise> premises;
};
std::string encode(const VevalLanding&);
VevalLanding decode_landing(const std::string&);

// veval's lowering: announces the selected assertions, reports assumptions an
// instance is checked without ("missing"), writes one product per landing
// instance into scratch/veval as evidence, and returns the landings (lower.cpp).
std::vector<VevalLanding> lower_for_veval(const front::Task&, const std::filesystem::path& scratch, Reporter);

} // namespace crisp::check
