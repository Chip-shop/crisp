#pragma once
// certify on: a certificate of one verdict for the verified checker vmc-check, in the format vmc-bundle-v1.
// Nothing here is trusted: a mistake can only make vmc-check reject.

#include "engine.hpp"

#include <filesystem>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

struct aiger;
class message_handlert;

namespace crisp::check {

// The programs that certify on runs and the IC3 backends, from the environment: CRISP_VMC_CHECK, CRISP_CADICAL and
// CRISP_IC3_BACKEND, which is builtin, abc (CRISP_ABC), ric3 (CRISP_RIC3) or external:COMMAND. Without it, this is builtin,
// and ABC as well if it is installed. Throws std::runtime_error if something is missing.
Certification certification_tools();

// DIR/top.aag: the design, with the goal as its bad state.
std::shared_ptr<aiger> read_top(const std::filesystem::path& dir);

// The literals of a design in the numbers of a binary file, by variable of output_aiger.
struct Numbering {
    static constexpr unsigned none = ~0u; // the design does not have the variable
    std::vector<unsigned> literal;

    unsigned of(unsigned lit) const; // throws std::runtime_error
};

// DIR/top.aig: the design of a proof, already in these numbers. It is smaller than top.aag and faster to check.
void write_top(aiger& top, const std::filesystem::path& dir);

// Write the cone of the goal for a search, with this many rounds of constraints that have no name.
void write_export(aiger&, const std::set<unsigned>& defined, std::size_t rounds, const std::filesystem::path&);

// A run to the bad state in its last cycle: the values of some literals, by cycle.
using Trace = std::vector<std::map<unsigned, bool>>;

// Write DIR/witness: the inputs of a run of the design, DIR/top.aag, to its bad state. A trace that is not empty shortens
// the search.
void write_counterexample(aiger& top, const std::filesystem::path& dir, message_handlert&, const Trace&);

// The circuit of one step is a part of the design. All literals are those of `top'.
struct StepCircuit {
    unsigned bad = 0;
    std::vector<unsigned> lemmas;  // assumed
    std::vector<unsigned> past;    // assumed in earlier cycles only
    std::set<unsigned> free;       // the cut registers
    std::set<std::string> dropped; // the constraints that drive its other cut nets, by name
};

// Write DIR/manifest.json, the cone of the proof in the design, the circuits of the steps and all proofs. `defined' are the inputs of the design
// that only constraints give a meaning. Returns a run to the bad state if the search for a proof finds one.
std::optional<Trace> write_proof(aiger& top, const std::vector<StepCircuit>&, const std::set<unsigned>& defined,
                                 const Certification&, const std::filesystem::path& dir, std::size_t threads);

// Look for a proof of TOP with the IC3 backend. If CaDiCaL confirms it, write it to DIR for
// ProofStep::invariant, and return true. A run to the bad state does not count.
bool find_invariant(aiger& top, const Certification&, const std::filesystem::path& dir);

// Write why a composed proof fails: DIR/manifest.json without proofs, the circuits of the steps with all constraints, and
// DIR/<step>/witness for each step with a trace that violates it: a run of the design in which the latches of the other
// steps are inputs, if Crisp finds one. If the IC3 backend finds a run of the design to its bad state in a short time, and
// `confirm' returns one for it, the latter is DIR/witness.
void write_blame(aiger& top, const std::vector<StepCircuit>&, const std::vector<Trace>& violations, const Certification&,
                 const std::function<std::optional<Trace>(Trace)>& confirm, const std::filesystem::path& dir, std::size_t threads);

} // namespace crisp::check
