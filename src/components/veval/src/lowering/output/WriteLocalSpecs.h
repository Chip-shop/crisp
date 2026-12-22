// One SystemVerilog file for each instance with assertions to check. It has a
// wrapper module around the instance's module, and states the landings there:
// what Crisp checks, in a form that a person can read and run.

#ifndef VEVAL_LOWERING_WRITELOCALSPECS_H
#define VEVAL_LOWERING_WRITELOCALSPECS_H

#include "lowering/LowerDesign.h"

#include <map>
#include <string>
#include <vector>

class namespacet;

namespace veval {
namespace lowering {

// A written file. Its comments say the same to a reader; a caller uses these
// fields and does not parse the file.
struct LocalSpecProduct {
    struct Assertion {
        std::string property;  // source property, design-qualified
        std::string label;     // the assertion's label in the wrapper
    };
    std::string path;
    std::string instance;
    std::size_t depth = 0;     // below the top
    std::string wrapper;       // module name in the file
    std::vector<Assertion> assertions;
};

struct ModuleSpecOptions {
    std::string top;
    std::string outDir;
    // The input port of an instance on the net that the properties are sampled
    // on. Without one, the wrapper has a clock of its own.
    std::map<std::string, std::string> clockPorts;
};

// Spell the port types that a wrapper cannot declare as plain vectors.
void prepareLocalPortTypes(std::vector<InstanceEdge>&, const namespacet&);

std::vector<LocalSpecProduct> writeModuleSpecs(const LoweredDesign&, const namespacet&, const ModuleSpecOptions&);

}  // namespace lowering
}  // namespace veval

#endif  // VEVAL_LOWERING_WRITELOCALSPECS_H
