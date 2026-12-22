// Lowers a design's properties with Crisp's steps (src/check/lower.cpp) and writes the module specifications:
// veval-lower DESIGN TOP FRONTEND OUT [INCLUDE]. Prints why a landing has no product.
#include "lowering/LowerDesign.h"
#include "lowering/output/WriteLocalSpecs.h"

#include <ebmc/transition_system.h>
#include <util/namespace.h>

#include <iostream>

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) return 2;
    try {
        veval::frontend::ElaborateOptions options;
        options.files = {argv[1]};
        options.top = argv[2];
        options.frontend = argv[3];
        if (argc == 6) options.includePaths = {argv[5]};
        auto design = veval::frontend::ElaboratedDesign::elaborate(options);
        const auto set = veval::sva::readProperties(design.transitionSystem(), design.messageHandler());
        const auto lowered = veval::lowering::lowerDesign(design, set);
        for (const auto& landing : lowered.landings)
            if (!landing.refusal.empty())
                std::cout << landing.edge->instance << ' ' << landing.property << ": " << landing.refusal << '\n';

        const namespacet ns(design.transitionSystem().symbol_table);
        veval::lowering::writeModuleSpecs(lowered, ns, {options.top, argv[4], {}});
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
