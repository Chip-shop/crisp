// The design's assertions and assumptions as SVA sentences. Lowering rewrites
// the design signals of a sentence into the ports of an instance; the product
// prints the result and the round trip compares it with the source.

#ifndef VEVAL_SVA_PROPERTIES_H
#define VEVAL_SVA_PROPERTIES_H

#include <util/std_expr.h>

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

class message_handlert;
class transition_systemt;

namespace veval {
namespace sva {

// Keep the result of the source scan in veval metadata. The Verilog
// lowering API can erase the distinction between case and logical equality.
inline constexpr char sourceXzOperator[] = "#veval_sva_xz_operator";
// The source has a sampled-value call with a gate or a clock argument.
inline constexpr char sourceSamplingArguments[] = "#veval_sva_sampling_arguments";

inline std::string xzConstruct(const exprt& expr) {
    const auto& scanned = expr.get(sourceXzOperator);
    if (!scanned.empty()) return id2string(scanned);
    if (expr.id() == ID_verilog_case_equality) return "===";
    if (expr.id() == ID_verilog_case_inequality) return "!==";
    if (expr.id() == ID_verilog_wildcard_equality) return "==?";
    if (expr.id() == ID_verilog_wildcard_inequality) return "!=?";

    for (const auto& op : expr.operands()) {
        auto found = xzConstruct(op);
        if (!found.empty()) return found;
    }
    return {};
}

struct Property {
    // As the design names it.
    std::string name;
    // Whether the source entry is an assume rather than an assert.
    bool isAssumption = false;
    // Labels starting with reset_contract state a fact of the initial state,
    // not an ordinary always-assumption or a proof obligation.
    bool isResetContract = false;
    // As elaborated.
    exprt original = nil_exprt{};
    // What a product states at each clock tick. An abort is at its head.
    exprt sentence = nil_exprt{};
};

struct UnsupportedProperty {
    std::string property;
    std::string reason;
    bool isAssumption = false;
    bool isResetContract = false;
};

struct PropertySet {
    std::vector<Property> properties;
    std::vector<UnsupportedProperty> unsupported;
    // Source posedge clock by property, using design-qualified names.
    std::map<std::string, std::string> samplingClocks;
};

// Every property of the design, or why it cannot be stated in a product.
PropertySet readProperties(const transition_systemt&, message_handlert&);

// The design signals of a sentence in a stable order. These, and only these,
// are what lowering substitutes.
std::vector<symbol_exprt> signals(const exprt& sentence);

// The signals of the `disable iff' condition of a sentence.
std::set<irep_idt> abortSignals(const exprt& sentence);

// The sentence without its `disable iff', which is stronger; nothing if it has none.
std::optional<exprt> withoutAbort(const exprt& sentence);

}  // namespace sva
}  // namespace veval

#endif  // VEVAL_SVA_PROPERTIES_H
