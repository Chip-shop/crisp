#pragma once
// Small refutations in the binary LRAT format, for vmc-check. Nothing here is trusted.
#include <filesystem>

namespace crisp::check {

// Refute FORMULA, a DIMACS file in which vmc-check states that a circuit is a part of the design, without a solver:
// copies of a gate are equal because their inputs are. Returns false, and writes nothing, if that is not enough.
bool prove_by_structure(const std::filesystem::path& formula, const std::filesystem::path& proof);

// Remove the clauses from PROOF that its last one does not need. A proof that cannot be read stays as it is.
void trim(const std::filesystem::path& proof);

} // namespace crisp::check
