// EBMC may state a port connection in parts: one equation for each element of
// an array, or a wire whose definition collects the outputs of several
// instances. Restore one equation between a port and the parent's side, the
// form that the connection map and the alias classes read.

#ifndef VEVAL_FRONTEND_PORTEQUATIONS_H
#define VEVAL_FRONTEND_PORTEQUATIONS_H

class exprt;
class transition_systemt;

namespace veval::frontend {

// Only equivalent or implied equations are added to the invariant.
void restorePortEquations(transition_systemt&);

// The array or struct whose elements, all of them and in order, `value` lists.
const exprt* copiedAggregate(const exprt& value);

}  // namespace veval::frontend

#endif  // VEVAL_FRONTEND_PORTEQUATIONS_H
