#pragma once

#include "front/front.hpp"

#include <chrono>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace crisp::check {

// Events travel over the task's pipe. Announce assertions before solving so
// their names survive a timeout or a failure in the engine.
struct Reporter {
    int fd;
    // Publish only the final attempt when an abstract query is refined.
    std::string* pending = nullptr;
    void write_events(const std::string&) const;
    void send(std::size_t index, const char* status, const std::string& detail = {}) const;
};

using Deadline = std::chrono::steady_clock::time_point;

// lower runs veval's lowering (spec 25) instead of the engine. instances
// lists the elaborated instances an obligation's for PATTERN selects (spec 47).
// search returns finite traces only to the untrusted checker socket.
// control reports the verdict of a composed proof's control, with no witness.
// trigger is vacuity on the SAT backend. certify writes a certificate of a verdict to SCRATCH/cert.
enum class EngineRun {
    validate_reset, discover, solve, solve_with_lasso, solve_primary, search, vacuity, trigger, lower, routes, instances, control, certify
};

// certify on: one check of a proof, and what it needs to be certified.
struct ProofStep {
    std::string id, property;      // id: the name of its directory
    std::vector<std::string> cuts;
    std::vector<std::size_t> uses; // the earlier steps whose properties it assumes
    std::vector<std::size_t> past; // the steps whose properties it assumes in earlier cycles only
    std::uint64_t depth = 1;       // the largest k-induction to try before an invariant
    std::string invariant;         // the certificate of new IC3 for this check, if there is one
    std::string violation;         // the trace that refuted this check, if there is one
};
struct Certification {
    std::vector<ProofStep> steps;  // none for a counterexample
    std::size_t goal = 0;          // the step that proves the goal
    std::string vmc_check, cadical;
    // The IC3 backends, see src/ic3/backend.hpp. None is trusted. At least one is there.
    bool builtin = false;
    std::vector<std::string> external; // a command, or empty
    std::string abc;                   // the program, or empty
    Deadline deadline;
    std::string witness;                 // of a counterexample: the trace or AIGER witness from EBMC, if there is one
    bool export_only = false;
    std::size_t rounds = 0;              // of an export: see write_export
    bool blame = false;                  // the claim is why the composed proof fails
};

// The extra inputs of one obligation of a composed proof (spec 47).
struct ObligationInputs {
    std::vector<std::string> assume; // proved lemmas: these assertions become assumptions (rule 4)
    std::vector<std::string> cuts;   // nets to free, passed verbatim to EBMC's cutpoints (E47)
    // Set if the composed proof may be circular: these assertions are assumed in earlier cycles only, and those of
    // `assume' up to the current cycle.
    std::optional<std::vector<std::string>> past{};
    std::string for_each{};          // EngineRun::instances: the instance PATTERN, relative to the top
    std::vector<std::pair<std::string, std::string>> inject{}; // checker module items
    std::optional<unsigned> query = std::nullopt; // index in the forked checker's base
    Certification certification{};   // EngineRun::certify
};

// Relaxed Slang can miss distinct clocks in sibling instances. Explicit
// off requires a common origin. Four-state and gate models check it themselves.
inline bool needs_clock_aliases(const front::Task& task) {
    return task.frontend.value == front::Frontend::slang && task.rtl_mode.value == front::RtlMode::relaxed &&
           task.multi_clock.value == front::MultiClock::off && !task.four_state.value && !task.clock_gate_contract;
}

// Spec 52 keeps a live solver for veval. The socket forks an unprepared
// model and applies each request's cuts and reset to its private copy.
bool lazy_elaboration(const front::Task&);
struct Resident;
enum class ResidentMode { live, fork_base };
std::shared_ptr<Resident> open_resident(const front::Task&, ResidentMode);

// Returns false when the task's undriven policy rejects the design. A solve
// run leaves out the assertions named in skip (a plugin decided them). With a
// resident session, the task's design comes from the session.
bool run_engine(const front::Task&, const std::filesystem::path& scratch, Reporter, EngineRun, Deadline,
                const std::set<std::string>& skip = {},
                const ObligationInputs& obligation = {}, Resident* resident = nullptr);

// Run a witness search in an interruptible process group. Each
// reported property number is a confirmed witness in a SAT model.
using Witness = std::function<void(std::size_t)>;
void run_shallow_bmc(Deadline, const std::function<void(const Witness&)>& search, const Witness& observed);

// The wildcards of properties PATTERN (spec 20).
using front::pattern_matches;

// The directories of PATH, searched as by execvp: the program's file, or empty.
std::string find_on_path(const std::string& program);
inline bool on_path(const std::string& program) { return !find_on_path(program).empty(); }

// The detail of a task the engine stopped before any check because the
// environment lacks a tool the task needs. Formatted like check_options.
std::string missing_spot_detail(const front::Task&, const std::string& assumption);

// One assertion that veval's lowering stated at an instance, and what its
// local check needs. The worker that lowers sends these to its parent.
struct VevalLanding {
    std::string property, instance;       // the source property and where it is checked
    std::size_t depth = 0;                // of the instance, below the top
    std::filesystem::path product;        // the generated specification
    std::string wrapper, label;           // its module and the assertion
    std::optional<front::Reset> reset;    // the input on the net of [design] reset
    std::string unsupported;              // why Crisp cannot run the check
    std::string missing;                  // what the check does without, for its explanation
};
std::string encode(const VevalLanding&);
VevalLanding decode_landing(const std::string&);

// veval's lowering: announces the selected assertions, writes one product per
// landing instance into scratch/veval, and returns the landings (lower.cpp).
void write_routes(const front::Task&, const std::filesystem::path&);
std::vector<VevalLanding> lower_for_veval(const front::Task&, const std::filesystem::path& scratch, Reporter);

} // namespace crisp::check
