#include "LowerDesign.h"

#include "lowering/Symbolic/CombinationalDefinitions.h"
#include "lowering/Symbolic/SignalAliases.h"
#include "lowering/connectivity/ConnectionMap.h"
#include "lowering/connectivity/OutsideDrivers.h"
#include "lowering/output/PrintLanding.h"
#include "lowering/output/WriteLocalSpecs.h"

#include <ebmc/transition_system.h>
#include <util/namespace.h>

namespace veval {
namespace lowering {

LoweredDesign lowerDesign(const frontend::ElaboratedDesign& design, const sva::PropertySet& set) {
    const auto& system = design.transitionSystem();
    const namespacet ns(system.symbol_table);
    LoweredDesign result;
    result.moduleNames = design.moduleNames;
    result.edges = connectionMap(system);
    findOutsideDrivers(system, result.edges);
    prepareLocalPortTypes(result.edges, ns);
    result.aliases = signalAliases(system);
    const symbolic::CombinationalDefinitions definitions(system, result.aliases);
    for (auto& landing : lowerProperties(set, result.edges, result.aliases, definitions)) {
        if (landing.refusal.empty()) printLanding(landing, ns);
        const bool isAssumed = landing.refusal.empty() && landing.isAssumption && !landing.isResetContract;
        auto copies = isAssumed ? copyToEqualPorts(landing) : std::vector<PropertyLanding>{};
        result.landings.push_back(std::move(landing));
        for (auto& copy : copies) {
            printLanding(copy, ns);
            result.landings.push_back(std::move(copy));
        }
    }
    result.premises = environment::premises(result.landings, result.edges, system, ns);
    return result;
}

} // namespace lowering
} // namespace veval
