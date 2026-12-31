#pragma once
// The lowering from an elaborated design to the inputs of writeModuleSpecs.
// Crisp (src/check/lower.cpp) and veval's tests both call it.

#include "frontend/rtl/ElaboratedDesign.h"
#include "frontend/sva/Properties.h"
#include "lowering/environment/LocalEnvironment.h"
#include "lowering/propagation/PropertyLowering.h"

#include <map>
#include <set>
#include <string>
#include <vector>

namespace veval {
namespace lowering {

struct LoweredDesign {
    // The landings point into the edges: move a LoweredDesign, do not copy it.
    std::set<std::string> moduleNames;
    std::vector<InstanceEdge> edges;
    std::map<irep_idt, irep_idt> aliases;
    std::vector<PropertyLanding> landings;
    // What the design guarantees at an instance.
    std::map<std::string, std::vector<environment::Premise>> premises;

    LoweredDesign() = default;
    LoweredDesign(LoweredDesign&&) = default;
    LoweredDesign& operator=(LoweredDesign&&) = default;
};

LoweredDesign lowerDesign(const frontend::ElaboratedDesign&, const sva::PropertySet&);

} // namespace lowering
} // namespace veval
