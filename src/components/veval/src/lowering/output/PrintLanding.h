// The SystemVerilog text of a landing, in the names of the wrapper module that
// a product declares: its ports, and u_dut for the instance.

#ifndef VEVAL_LOWERING_PRINTLANDING_H
#define VEVAL_LOWERING_PRINTLANDING_H

#include "lowering/propagation/PropertyLowering.h"

class namespacet;

namespace veval {
namespace lowering {

// Set the text of a landing, or the reason why it has none.
void printLanding(PropertyLanding&, const namespacet&);

}  // namespace lowering
}  // namespace veval

#endif  // VEVAL_LOWERING_PRINTLANDING_H
