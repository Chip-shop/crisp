#ifndef VEVAL_LOWERING_SYMBOLIC_PROPERTYSUBSTITUTION_H
#define VEVAL_LOWERING_SYMBOLIC_PROPERTYSUBSTITUTION_H

#include "BitRewriting.h"

#include <optional>

namespace veval {
namespace lowering {
namespace symbolic {

using Substitution = std::map<irep_idt, exprt>;

exprt substituteAtoms(exprt sentence, const Substitution&);

// Whether two sentences are the same up to the bit rewrites of a round trip.
// Complements are simplified only for a route that carried one.
bool sameSentence(exprt a, exprt b, bool complements);

// Did this edge carry some signal as the complement of a port?
bool usesComplement(const Substitution&);

// Undo one edge: put the parent's names back for the child's ports and
// reverse every claimed rebase. Nothing when it cannot be undone.
std::optional<exprt> undoHop(exprt landed, const Substitution&, const std::vector<ClaimedRebase>&);

}  // namespace symbolic
}  // namespace lowering
}  // namespace veval

#endif
