#pragma once
// IC3/PDR (Bradley, VMCAI 2011; Een, Mishchenko, Brayton, FMCAD 2011) with certificates.

#include "answer.hpp"

namespace crisp::ic3 {

// Whether the circuit can reach a bad state. The certificate or the run is not trusted; the run has been simulated.
// Throws std::bad_alloc if the memory is not enough. A thorough search spends more on the generalization of each cube: it is
// slower on most circuits, but some, such as those with several counters, need it.
Answer check(const aiger&, const Stop&, bool thorough = false);

} // namespace crisp::ic3
