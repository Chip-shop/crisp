#ifndef VEVAL_LOWERING_OUTSIDEDRIVERS_H
#define VEVAL_LOWERING_OUTSIDEDRIVERS_H

#include "ConnectionMap.h"

namespace veval {
namespace lowering {

// Set InstanceEdge::outsideDriven where the design drives a signal of an
// instance, or of an instance inside it, from outside and not through a port:
// `assign u.data = x', or an interface that another module drives. In a check
// of the module alone nothing drives that signal, and a variable would keep
// its value, so a proof there says nothing about the design.
// EBMC marks the X bits of a net in a signal of its own, NET::unknown; X from
// outside is found where that signal is defined, but not in every net it reaches.
void findOutsideDrivers(const transition_systemt&, std::vector<InstanceEdge>&);

}  // namespace lowering
}  // namespace veval

#endif  // VEVAL_LOWERING_OUTSIDEDRIVERS_H
