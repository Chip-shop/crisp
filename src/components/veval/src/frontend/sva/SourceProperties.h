// EBMC's transition relation carries each property lowered for a solver. The
// sentences and the products need three things that the lowering hides: the
// operators whose meaning depends on X or Z, the declarations of assertion
// local variables, and the values that EBMC moved out into auxiliary wires.

#ifndef VEVAL_SVA_SOURCEPROPERTIES_H
#define VEVAL_SVA_SOURCEPROPERTIES_H

class symbol_tablet;
class transition_systemt;

namespace veval::sva {

// Restore them in the properties of the system, from the type-checked modules.
void readSourceProperties(const symbol_tablet& source, transition_systemt&);

}  // namespace veval::sva

#endif  // VEVAL_SVA_SOURCEPROPERTIES_H
