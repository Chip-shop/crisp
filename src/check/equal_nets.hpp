#pragma once
// Nets of a circuit that always carry equal or opposite values, by induction over one cycle (signal correspondence:
// van Eijk, "Sequential equivalence checking based on structural similarities", TCAD 2000).

#include <functional>
#include <vector>

struct aiger;
class message_handlert;

namespace crisp::check {

// For each variable, a literal of an earlier variable that it always equals, or its own. The circuit's variables must be
// in topological order, as in a binary AIGER file. The constraints in `now' hold up to the current cycle, the others
// before it. Empty if no nets are equal or `stop' ends the search.
std::vector<unsigned> equal_nets(const aiger&, const std::vector<unsigned>& now, message_handlert&,
                                 const std::function<bool()>& stop);

} // namespace crisp::check
