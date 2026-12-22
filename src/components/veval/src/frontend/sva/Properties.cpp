#include "Properties.h"
#include "ClockSampling.h"
#include "LocalVariables.h"

#include "frontend/rtl/ElaboratedDesign.h"

#include <ebmc/ebmc_properties.h>
#include <ebmc/transition_system.h>
#include <temporal-logic/normalize_property.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/property.h>
#include <util/expr_util.h>
#include <verilog/sva_expr.h>

#include <algorithm>
#include <functional>
#include <stdexcept>

namespace veval {
namespace sva {

namespace {

bool hasDisableIff(const exprt& expr) {
    return has_subexpr(expr, ID_sva_disable_iff) || has_subexpr(expr, ID_sva_sequence_disable_iff);
}

// Whether the final component of a hierarchical label starts with reset_contract.
bool resetContractLabel(const std::string& name) {
    return name.compare(name.rfind('.') + 1, 14, "reset_contract") == 0;
}

// The normalized property. EBMC normalizes `disable iff' to `accept_on'. Keep
// the abort at the head instead: it can be dropped where its signals are missing.
exprt sentenceOf(const exprt& original, const exprt& normalized) {
    if (!hasDisableIff(original)) return normalized;
    const auto refuse = [](const std::string& why) { throw std::runtime_error("DISABLE-IFF-SHAPE: " + why); };

    const exprt* head = original.id() == ID_sva_assume ? &original.operands()[0] : &original;
    const bool underAlways = head->id() == ID_sva_always;
    if (underAlways) head = &head->operands()[0];
    if (head->id() != ID_sva_disable_iff) refuse("the abort is not at the head of the property");
    const auto& abort = to_sva_disable_iff_expr(*head);
    const auto& condition = abort.condition();
    const auto& body = abort.property();
    if (hasDisableIff(condition) || hasDisableIff(body)) refuse("more than one `disable iff' in one property");
    if (condition.type().id() != ID_bool || has_temporal_operator(condition))
        refuse("the abort condition is not a state predicate");

    auto sentence = normalize_property(underAlways ? exprt{sva_always_exprt{body}} : body);
    // The product samples at each clock tick, so drop the implicit `always'.
    if (underAlways && body.id() != ID_sva_always && sentence.id() == ID_sva_always)
        sentence = exprt{to_sva_always_expr(sentence).op()};
    return sva_disable_iff_exprt{condition, std::move(sentence)};
}

// Whether EBMC can assume the property. It has no encoding for some properties
// with an abort, and stating one would cost the product all its checks.
bool canAssume(const exprt& normalized) {
    if (!bmc_exact_aborts(normalized)) return false;
    const bool aborts = has_subexpr(normalized, [](const exprt& e) {
        return e.id() == ID_sva_accept_on || e.id() == ID_sva_reject_on ||
               e.id() == ID_sva_sync_accept_on || e.id() == ID_sva_sync_reject_on;
    });
    return !aborts || !has_subexpr(normalized, [](const exprt& e) {
        if (e.id() != ID_not && e.id() != ID_sva_not) return false;
        const auto& id = to_unary_expr(e).op().id();
        return id == ID_sva_weak || id == ID_sva_strong || id == ID_sva_implicit_weak || id == ID_sva_implicit_strong;
    });
}

// Why a product cannot state the property faithfully, or "" when it can.
std::string lostConstruct(const exprt& expr) {
    if (expr.get_bool(sourceSamplingArguments))
        return "a gated or explicitly clocked sampled-value call is unsupported: "
               "its gate or clock is not modelled";
    if (expr.id() == ID_nondet_symbol || expr.id() == ID_constraint_select_one)
        return "the property reads a value that the design leaves open, such as an "
               "uninitialized local of a function";
    for (const auto& operand : expr.operands())
        if (auto lost = lostConstruct(operand); !lost.empty()) return lost;
    return {};
}

}  // namespace

PropertySet readProperties(const transition_systemt& transitionSystem, message_handlert& messageHandler) {
    PropertySet result;
    SamplingCheck sampling(transitionSystem);

    for (const auto& property : ebmc_propertiest::from_transition_system(transitionSystem, messageHandler).properties) {
        Property read{frontend::displayName(id2string(property.identifier)), property.is_assumption()};
        read.isResetContract = resetContractLabel(read.name);
        read.original = property.original_expr;
        try {
            const auto refuse = [](const std::string& why) { throw std::runtime_error(why); };
            // Its expression is only a placeholder.
            if (property.is_unsupported()) refuse(property.description);
            if (read.original.is_nil()) refuse("the statement is in a branch that is never taken");
            if (!is_LTL(property.normalized_expr) && !is_SVA(property.normalized_expr)) refuse("not LTL or SVA");

            auto xz = xzConstruct(read.original);
            if (xz.empty()) xz = xzConstruct(property.normalized_expr);
            if (!xz.empty())
                refuse("XZ-CONSTRUCT: uses `" + xz + "', whose meaning depends on X and Z. Lowering makes "
                       "it ordinary equality, a different property than the one written");
            if (read.original.id() == ID_sva_cover)
                refuse("a cover statement is not an obligation; reaching it is not a "
                       "refutation, and this tool decides obligations only");
            if (const auto lost = lostConstruct(read.original); !lost.empty()) refuse(lost);
            if (const auto why = sampling.refusal(property.identifier, read.original); !why.empty()) refuse(why);

            if (read.isAssumption && !canAssume(property.normalized_expr)) refuse("EBMC cannot assume it with its abort");

            if (hasLocalVariables(read.original)) {
                if (read.isAssumption || read.isResetContract)
                    refuse("SVA-LOCALS: assumptions with local variables are unsupported");
                read.sentence = localVariableSentence(read.original);
            } else {
                read.sentence = sentenceOf(read.original, property.normalized_expr);
            }
        } catch (const std::exception& error) {
            result.unsupported.push_back({read.name, error.what(), read.isAssumption, read.isResetContract});
            continue;
        }
        if (auto net = sampling.clock(property.identifier, read.original); !net.empty())
            result.samplingClocks[read.name] = std::move(net);
        result.properties.push_back(std::move(read));
    }
    return result;
}

std::vector<symbol_exprt> signals(const exprt& sentence) {
    std::vector<symbol_exprt> result;
    std::set<irep_idt> seen;
    sentence.visit_pre([&](const exprt& e) {
        if (e.id() == ID_symbol && !e.get_bool("#veval_sva_function_local") && !e.get_bool("#veval_sva_local") &&
            seen.insert(to_symbol_expr(e).identifier()).second)
            result.push_back(to_symbol_expr(e));
    });
    std::sort(result.begin(), result.end(), [](const symbol_exprt& a, const symbol_exprt& b) {
        return id2string(a.identifier()) < id2string(b.identifier());
    });
    return result;
}

std::set<irep_idt> abortSignals(const exprt& sentence) {
    std::set<irep_idt> result;
    if (sentence.id() == ID_sva_disable_iff)
        for (const auto& symbol : signals(to_sva_disable_iff_expr(sentence).condition()))
            result.insert(symbol.identifier());
    return result;
}

std::optional<exprt> withoutAbort(const exprt& sentence) {
    if (sentence.id() != ID_sva_disable_iff) return {};
    return to_sva_disable_iff_expr(sentence).property();
}

}  // namespace sva
}  // namespace veval
