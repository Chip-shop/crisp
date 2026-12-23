#pragma once
// certify on: a certificate of one verdict for the verified checker vmc-check, in the format vmc-bundle-v1.
// Nothing here is trusted: a mistake can only make vmc-check reject.

#include "engine.hpp"

#include <filesystem>
#include <memory>
#include <set>
#include <string>
#include <vector>

struct aiger;
class message_handlert;

namespace crisp::check {

// DIR/top.aag: the design, with the goal as its bad state.
std::shared_ptr<aiger> read_top(const std::filesystem::path& dir);

// Write DIR/witness: the inputs of a run of the design to its bad state.
void write_counterexample(const aiger& top, const std::filesystem::path& dir, message_handlert&);

// The circuit of one step is a part of the design. All literals are those of top.aag.
struct StepCircuit {
    unsigned bad = 0;
    std::vector<unsigned> lemmas;  // assumed
    std::set<unsigned> free;       // the cut registers
    std::set<std::string> dropped; // the constraints that drive its other cut nets, by name
};

// Write DIR/manifest.json, the circuits of the steps and all proofs. `defined' are the inputs of the design
// that only constraints give a meaning.
void write_proof(aiger& top, const std::vector<StepCircuit>&, const std::set<unsigned>& defined, const Certification&,
                 const std::filesystem::path& dir, std::size_t threads);

} // namespace crisp::check
