// What the design itself guarantees to the module of an instance.
//
// A reset contract holds in the initial state only. A combinational clamp in
// the parent bounds an input. Logic that is not recognized gives no premise.

#ifndef VEVAL_ENVIRONMENT_ENVIRONMENT_H
#define VEVAL_ENVIRONMENT_ENVIRONMENT_H

#include "lowering/connectivity/ConnectionMap.h"
#include "lowering/propagation/PropertyLowering.h"

#include <map>
#include <string>
#include <vector>

class namespacet;
class transition_systemt;

namespace veval {
namespace environment {

struct Premise {
    enum class Source {
        ResetContract,  // true in the initial state
        Clamp,          // true in every state
    };
    Source source;
    // The predicate of a reset contract, in the names of the design.
    exprt predicate = nil_exprt{};
    // The premise as SystemVerilog in module-local names.
    std::string expression;
    // The expression and where it comes from, for a reader.
    std::string shown;
};

// The premises by instance path.
std::map<std::string, std::vector<Premise>> premises(const std::vector<lowering::PropertyLanding>&,
                                                     const std::vector<lowering::InstanceEdge>&,
                                                     const transition_systemt&, const namespacet&);

}  // namespace environment
}  // namespace veval

#endif  // VEVAL_ENVIRONMENT_ENVIRONMENT_H
