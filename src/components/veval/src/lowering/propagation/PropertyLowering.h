// Carry the properties of a design down its module hierarchy. An instance edge
// binds the signals of the parent to the ports of the child. Rewriting a
// sentence through these bindings gives a landing, the property in the names
// of the child. Undoing every step must give back the source sentence.

#ifndef VEVAL_LOWERING_PROPERTYLOWERING_H
#define VEVAL_LOWERING_PROPERTYLOWERING_H

#include "frontend/sva/Properties.h"
#include "lowering/Symbolic/BitRewriting.h"
#include "lowering/Symbolic/CombinationalDefinitions.h"
#include "lowering/connectivity/ConnectionMap.h"

#include <map>
#include <string>
#include <utility>
#include <vector>

namespace veval {
namespace lowering {

// A property at an instance that it reached.
struct PropertyLanding {
    std::string property;  // the source property
    bool isAssumption = false;
    // A fact of the initial state only, never an assumption for every cycle.
    bool isResetContract = false;
    // An assertion without its `disable iff', because a signal of the condition
    // did not arrive. The assertion is stronger: a proof holds for the source,
    // but a counterexample may not.
    bool abortDropped = false;
    // Nothing in this instance drives a signal of the property, so it cannot
    // establish the property.
    bool inputsOnly = false;

    // In the edges that were given to lowerProperties.
    const InstanceEdge* edge = nullptr;

    // Why a product cannot state the landing; empty when it can.
    std::string refusal;

    // The property in the names of this instance, and as it was one step above.
    exprt sentence = nil_exprt{}, source = nil_exprt{};

    // The step from `source' to `sentence', for the round trip: definitions of
    // the parent that were expanded first, whole signals, and selected bits.
    std::map<irep_idt, exprt> expandedDefinitions;
    std::map<irep_idt, exprt> substitution;
    std::vector<symbolic::ClaimedRebase> rebases;

    // The same for a reader. The definitions are those of the whole route.
    std::vector<std::string> definitions;
    std::vector<std::pair<std::string, std::string>> bindings;  // signal, port

    // The SystemVerilog text, from printLanding: the declarations of property
    // local variables, the functions that the text calls, and the text.
    std::string declarations, text;
    std::map<std::string, std::string> functions;
};

// The landings of every property, sorted by property. An assumption has one for
// each instance that it reached at least in part. An assertion has only those
// to check: it follows the single child that has it whole, until several
// children have it or nothing below drives its signals.
std::vector<PropertyLanding> lowerProperties(const sva::PropertySet&, const std::vector<InstanceEdge>&,
                                             const std::map<irep_idt, irep_idt>& aliases,
                                             const symbolic::CombinationalDefinitions&);

// Further landings of an assumption where several input ports are bound to one
// parent signal. Each reads another of these ports instead.
std::vector<PropertyLanding> copyToEqualPorts(const PropertyLanding& assumption);

}  // namespace lowering
}  // namespace veval

#endif  // VEVAL_LOWERING_PROPERTYLOWERING_H
