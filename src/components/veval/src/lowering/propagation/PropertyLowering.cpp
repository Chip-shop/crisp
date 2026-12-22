#include "PropertyLowering.h"

#include "frontend/rtl/ElaboratedDesign.h"
#include "frontend/sva/LocalVariables.h"
#include "lowering/Symbolic/PropertySubstitution.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/format_expr.h>
#include <util/std_expr.h>

#include <algorithm>
#include <array>
#include <functional>
#include <optional>
#include <set>
#include <sstream>

namespace veval {
namespace lowering {

using symbolic::bitWidth;

namespace {

std::string display(const irep_idt& identifier) {
    return frontend::displayName(id2string(identifier));
}

bool inside(const std::string& name, const std::string& instance) {
    return name.size() > instance.size() && name[instance.size()] == '.' &&
           name.compare(0, instance.size(), instance) == 0;
}

// One invertible run: port[portLo +: width] == signal[sigLo +: width].
// A concatenation can contribute several runs; rewriting must cover every read.
struct Slice {
    symbol_exprt port;
    std::vector<Segment> segments;
    // Coverage of the entire source value, including layouts with multiple
    // runs and repeated bits. Signing/printing restrictions are checked by
    // the expression rewriter, independently of physical coverage.
    bool wholeSignal = false;
};

// The ports of an instance by the parent signal that they carry.
struct PortIndex {
    std::map<irep_idt, symbol_exprt> whole;
    std::map<irep_idt, symbol_exprt> complemented;  // port == ~signal
    std::map<irep_idt, std::vector<Slice>> slices;
    // The ports and signals that the instance drives.
    std::set<irep_idt> driven;

    bool carries(const irep_idt& signal) const { return whole.count(signal) || slices.count(signal); }
};

// Record a == ~b in both directions. Require a bare signal of the same type
// so complementing is an exact inverse.
using Complements = std::map<irep_idt, symbol_exprt>;

Complements collectComplements(const std::vector<InstanceEdge>& edges) {
    Complements result;
    for (const auto& edge : edges)
        for (const auto& binding : edge.bindings) {
            const auto& rhs = binding.parentExpr;
            if (rhs.id() != ID_bitnot && rhs.id() != ID_not) continue;
            const auto& op = to_unary_expr(rhs).op();
            if (op.id() != ID_symbol) continue;
            const auto& source = to_symbol_expr(op);
            if (source.type() != binding.port.type()) continue;
            result.emplace(binding.port.get_identifier(), source);
            result.emplace(source.get_identifier(), binding.port);
        }
    return result;
}

bool transparentBitCast(const exprt& expression) {
    if (expression.id() != ID_typecast) return true;
    const auto& op = to_typecast_expr(expression).op();
    const auto width = bitWidth(expression.type());
    return width > 0 && width == bitWidth(op.type()) &&
           (expression.type().id() == ID_signedbv) == (op.type().id() == ID_signedbv);
}

// SV concatenations pack bare signed vectors as unsigned bit members. The
// frontend makes this packing explicit; unlike a cast on a source expression,
// it changes no member bits or the interpretation of a transported read.
bool concatSymbolPackingCast(const exprt& expression, bool concatMember) {
    if (!concatMember || expression.id() != ID_typecast) return false;
    const auto& op = to_typecast_expr(expression).op();
    return expression.type().id() == ID_unsignedbv && op.id() == ID_symbol &&
           op.type().id() == ID_signedbv && bitWidth(op.type()) > 0 &&
           bitWidth(expression.type()) == bitWidth(op.type());
}

// A concat is unsigned in SV, even when it explicitly repeats a sign bit.
// The frontend casts that fixed-width value to the declared signed port at
// the assignment boundary. This one exact outer context conversion preserves
// all bits; it licenses no signed/unsigned source-expression equivalence.
const exprt& layoutExpression(const PortBinding& binding) {
    const auto& expression = binding.parentExpr;
    if (expression.id() == ID_typecast) {
        const auto& op = to_typecast_expr(expression).op();
        if (expression.type() == binding.port.type() &&
            op.id() == ID_concatenation && bitWidth(op.type()) > 0 &&
            bitWidth(op.type()) == bitWidth(binding.port.type())) return op;
    }
    return expression;
}

// Recover a fixed bit layout once per binding. Every member's typed width
// contributes to its position, including constants; only source-backed runs
// are recorded. Repeated source bits deliberately retain all their copies.
// Width-changing casts and unresolved indices have no guessed layout.
std::vector<std::pair<irep_idt, Slice>> fixedMemberLayout(
    const PortBinding& binding) {
    std::map<irep_idt, std::vector<Segment>> runs;
    std::map<irep_idt, mp_integer> sourceWidths;
    std::function<bool(const exprt&, const mp_integer&, bool)> member =
        [&](const exprt& expression, const mp_integer& portLo,
            bool concatMember) {
            const auto occupies = bitWidth(expression.type());
            if (occupies <= 0) return false;
            if (expression.id() == ID_typecast) {
                const auto& op = to_typecast_expr(expression).op();
                return (transparentBitCast(expression) ||
                        concatSymbolPackingCast(expression, concatMember)) &&
                       member(op, portLo, false);
            }
            if (expression.id() == ID_concatenation) {
                mp_integer at = portLo;
                for (auto it = expression.operands().rbegin();
                     it != expression.operands().rend(); ++it) {
                    if (!member(*it, at, true)) return false;
                    at += bitWidth(it->type());
                }
                return at - portLo == occupies;
            }
            if (expression.is_constant()) return true;
            const exprt* source = &expression;
            mp_integer low = 0;
            if (expression.id() == ID_extractbits ||
                expression.id() == ID_extractbit) {
                source = &expression.operands()[0];
                auto index = numeric_cast<mp_integer>(expression.operands()[1]);
                if (!index.has_value()) return false;
                low = *index;
            }
            if (source->id() != ID_symbol) return false;
            const auto sourceWidth = bitWidth(source->type());
            // New layouts use normalized, descending, zero-based IR vectors.
            // Nonzero declaration offsets/directions need a separately
            // established frontend convention before this path can use them.
            if (!source->type().get(ID_C_offset).empty() &&
                source->type().get(ID_C_offset) != "0") return false;
            if (source->type().get_bool(ID_C_increasing)) return false;
            if (sourceWidth <= 0 || low < 0 || low + occupies > sourceWidth)
                return false;
            const auto name = to_symbol_expr(*source).get_identifier();
            sourceWidths[name] = sourceWidth;
            runs[name].push_back({portLo, low, occupies});
            return true;
        };
    if (bitWidth(binding.port.type()) != bitWidth(binding.parentExpr.type()) ||
        !member(layoutExpression(binding), 0, false)) return {};
    std::vector<std::pair<irep_idt, Slice>> result;
    for (auto& entry : runs) {
        // Coverage, not the number of runs, decides whether a whole unsigned
        // read is available. This is not a claim of a bijective layout.
        mp_integer covered = 0;
        auto ordered = entry.second;
        std::sort(ordered.begin(), ordered.end(), [](const Segment& a,
                                                    const Segment& b) {
            return a.sigLo < b.sigLo;
        });
        for (const auto& run : ordered) {
            if (run.sigLo > covered) break;
            covered = std::max(covered, mp_integer(run.sigLo + run.width));
        }
        result.emplace_back(entry.first, Slice{binding.port, std::move(entry.second),
                                              covered == sourceWidths[entry.first]});
    }
    return result;
}

// By name only, to tell whether a property arrived with more than its clock.
bool clockOrReset(const std::string& shown) {
    static const std::set<std::string> names{"clk", "clock", "clk_i", "rst", "reset", "rst_n", "rst_ni", "resetn", "rstn"};
    return names.count(shown.substr(shown.rfind('.') + 1)) != 0;
}

// Undo the steps from a landing to the top, the landing first, and compare the
// result with the source sentence.
bool roundTripsToTop(const exprt& original, const std::vector<const PropertyLanding*>& hops) {
    exprt back = hops.front()->sentence;
    const bool abortDropped = hops.front()->abortDropped;
    // The abort is missing from every hop below the one that dropped it.
    const auto written = [abortDropped](const exprt& sentence) {
        return abortDropped ? sva::withoutAbort(sentence).value_or(sentence) : sentence;
    };
    bool complements = false;
    for (const auto* hop : hops) {
        auto undone = symbolic::undoHop(std::move(back), hop->substitution, hop->rebases);
        if (!undone) return false;
        back = std::move(*undone);
        complements = complements || symbolic::usesComplement(hop->substitution);
        if (!hop->expandedDefinitions.empty()) {
            auto source = written(hop->source);
            if (!symbolic::sameSentence(symbolic::substituteAtoms(source, hop->expandedDefinitions), back, complements))
                return false;
            // Definitions came from unconditional same-cycle RTL equalities.
            // Restore the source only after checking the complete expression,
            // rather than guessing an inverse of an arithmetic operation.
            back = std::move(source);
        }
    }
    return symbolic::sameSentence(written(original), std::move(back), complements);
}

// Every step of the search crosses one instance edge.
class RouteSearch {
public:
    RouteSearch(const std::vector<InstanceEdge>& edges, const std::map<irep_idt, irep_idt>& aliases,
                const symbolic::CombinationalDefinitions& definitions)
        : aliases(aliases), definitions(definitions) {
        const auto complements = collectComplements(edges);
        crossings.reserve(edges.size());
        for (const auto& edge : edges) {
            crossings.push_back({&edge, {}, {}});
            for (const auto& binding : edge.bindings) index(binding, complements, crossings.back());
        }
    }

    // Each landing of a property, whole or in part.
    std::vector<PropertyLanding> lower(const sva::Property&) const;

private:
    struct Crossing {
        const InstanceEdge* edge;
        // By the signal in the binding, and by the representative of its aliases.
        PortIndex direct, canonical;
    };
    // The property where it arrived, and without its abort if that may be dropped.
    struct Arrived {
        const sva::Property& property;
        exprt sentence;
        bool abortDropped = false;
        std::vector<symbol_exprt> signals = sva::signals(sentence);
        std::optional<exprt> body = property.isAssumption || property.isResetContract
                                        ? std::nullopt : sva::withoutAbort(sentence);
        std::vector<symbol_exprt> bodySignals = body ? sva::signals(*body) : std::vector<symbol_exprt>{};
    };
    struct Carried {
        PropertyLanding landing;
        bool whole = true;
        bool any = false;  // a signal besides clock and reset arrived
    };

    irep_idt canonical(const irep_idt& name) const {
        const auto alias = aliases.find(name);
        return alias == aliases.end() ? name : alias->second;
    }
    void index(const PortBinding&, const Complements&, Crossing&) const;
    Carried carry(const exprt& sentence, const std::vector<symbol_exprt>& signals, const Crossing&) const;
    std::optional<PropertyLanding> cross(const Arrived&, const Crossing&) const;
    std::optional<PropertyLanding> crossExpanded(const Arrived&, const Crossing&) const;

    const std::map<irep_idt, irep_idt>& aliases;
    const symbolic::CombinationalDefinitions& definitions;
    std::vector<Crossing> crossings;
};

void RouteSearch::index(const PortBinding& binding, const Complements& complements, Crossing& crossing) const {
    const auto& port = binding.port;
    const auto each = [&](const irep_idt& signal, const auto& record) {
        record(crossing.direct, signal);
        record(crossing.canonical, canonical(signal));
    };
    const auto isOutside = [&](const irep_idt& signal) { return !inside(display(signal), crossing.edge->instance); };

    if (binding.kind == BindingKind::Whole) {
        const auto* source = &binding.parentExpr;
        while (source->id() == ID_typecast) source = &to_typecast_expr(*source).op();
        const auto& signal = to_symbol_expr(*source).get_identifier();
        if (!isOutside(signal)) return;
        each(signal, [&](PortIndex& ports, const irep_idt& key) {
            ports.whole.emplace(key, port);
            if (binding.isOutput) ports.driven.insert({key, port.get_identifier()});
        });
        // The net is the complement of another signal, which is then the
        // complement of this port.
        const auto complement = complements.find(signal);
        if (complement != complements.end() && complement->second.type() == port.type())
            each(complement->second.get_identifier(), [&](PortIndex& ports, const irep_idt& key) {
                ports.complemented.emplace(key, port);
                if (binding.isOutput) ports.driven.insert(key);
            });
    } else if (binding.kind == BindingKind::Partial) {
        for (const auto& [signal, slice] : fixedMemberLayout(binding)) {
            if (!isOutside(signal)) continue;
            each(signal, [&, &slice = slice](PortIndex& ports, const irep_idt& key) {
                ports.slices[key].push_back(slice);
                if (binding.isOutput) ports.driven.insert({key, port.get_identifier()});
            });
        }
    } else if (binding.kind == BindingKind::Computed && !binding.isOutput) {
        // The front end inlines `assign v = ~s' into the binding as often as it
        // keeps the wire.
        const auto& value = binding.parentExpr;
        if (value.id() != ID_bitnot && value.id() != ID_not) return;
        const auto& source = to_unary_expr(value).op();
        if (source.id() == ID_symbol && source.type() == port.type())
            each(to_symbol_expr(source).get_identifier(),
                 [&](PortIndex& ports, const irep_idt& key) { ports.complemented.emplace(key, port); });
    }
}

// Rewrite the sentence through the bindings of one edge, which hold in every
// cycle. A signal that no binding carries leaves the landing incomplete.
RouteSearch::Carried RouteSearch::carry(const exprt& sentence, const std::vector<symbol_exprt>& signals,
                                        const Crossing& crossing) const {
    Carried carried;
    auto& landing = carried.landing;
    landing.edge = crossing.edge;
    landing.sentence = sentence;
    landing.inputsOnly = true;
    bool complemented = false;

    for (const auto& symbol : signals) {
        const auto& identifier = symbol.get_identifier();
        const auto shown = display(identifier);
        const auto arrives = [&](const std::string& port, bool driven) {
            landing.bindings.emplace_back(shown, port);
            if (driven) landing.inputsOnly = false;
            carried.any |= !clockOrReset(port);
        };
        // The signal can already be one of this instance.
        if (inside(shown, crossing.edge->instance)) {
            arrives(shown, true);
            continue;
        }
        // Keep the binding of the signal itself when it has one. Two aliases on
        // one port would lose their equality, which the child alone cannot know.
        const bool isDirect = crossing.direct.carries(identifier);
        const auto& ports = isDirect ? crossing.direct : crossing.canonical;
        const auto key = isDirect ? identifier : canonical(identifier);
        const auto through = [&](const symbol_exprt& port) {
            // A net on both an input and an output is driven by the child.
            arrives(display(port.get_identifier()), ports.driven.count(port.get_identifier()) ||
                                                        crossing.canonical.driven.count(canonical(identifier)));
        };

        if (const auto whole = ports.whole.find(key); whole != ports.whole.end()) {
            // The port can have another type with the same bits, such as a
            // vector for a packed struct.
            landing.substitution.emplace(identifier, typecast_exprt::conditional_cast(whole->second, symbol.type()));
            through(whole->second);
            continue;
        }
        if (const auto slices = ports.slices.find(key); slices != ports.slices.end()) {
            // The property may read only bits that the port carries.
            const bool isCarried = std::any_of(slices->second.begin(), slices->second.end(), [&](const Slice& slice) {
                auto attempt = landing.sentence;
                bool wholeRead = false;
                if (!symbolic::rebase(attempt, identifier, slice.port, slice.segments, slice.wholeSignal, &wholeRead))
                    return false;
                landing.sentence = std::move(attempt);
                landing.rebases.push_back({symbol, slice.port, slice.segments, slice.wholeSignal, wholeRead});
                through(slice.port);
                return true;
            });
            if (!isCarried) carried.whole = false;
            continue;
        }
        const auto complement = ports.complemented.find(key);
        if (complement != ports.complemented.end() && complement->second.type() == symbol.type()) {
            landing.substitution.emplace(identifier, symbolic::complementOf(complement->second));
            complemented = true;
            through(complement->second);
            continue;
        }
        carried.whole = false;
    }

    if (signals.empty()) carried.whole = false;
    if (!carried.whole) {
        landing.sentence = nil_exprt{};
    } else {
        landing.sentence = symbolic::substituteAtoms(std::move(landing.sentence), landing.substitution);
        if (complemented) symbolic::simplifyComplements(landing.sentence);
    }
    return carried;
}

// The property at one instance, or nothing if it did not arrive.
std::optional<PropertyLanding> RouteSearch::cross(const Arrived& from, const Crossing& crossing) const {
    auto carried = carry(from.sentence, from.signals, crossing);
    carried.landing.abortDropped = from.abortDropped;
    if (!carried.whole && from.body) {
        auto body = carry(*from.body, from.bodySignals, crossing);
        if (body.whole) {
            carried = std::move(body);
            carried.landing.abortDropped = true;
        }
    }
    if (!carried.whole && !carried.any) return {};

    auto& landing = carried.landing;
    landing.property = from.property.name;
    landing.isAssumption = from.property.isAssumption;
    landing.isResetContract = from.property.isResetContract;
    landing.source = from.sentence;
    // Such an assertion can hold for any input.
    if (landing.abortDropped || sva::hasLocalVariables(from.sentence)) landing.inputsOnly = false;
    if (!carried.whole) landing.refusal = "arrives partial";
    return std::move(landing);
}

// Replace the parent signals that do not cross the edge by their combinational
// definitions. Nothing, unless that carries the whole property.
std::optional<PropertyLanding> RouteSearch::crossExpanded(const Arrived& from, const Crossing& crossing) const {
    const auto& instance = crossing.edge->instance;
    auto expanded = definitions.expand(from.signals, instance, [&](const symbol_exprt& symbol) {
        const auto& id = symbol.get_identifier();
        return inside(display(id), instance) || crossing.direct.carries(id) || crossing.canonical.carries(canonical(id));
    });
    if (expanded.empty()) return {};

    auto landing = cross({from.property, symbolic::substituteAtoms(from.sentence, expanded), from.abortDropped}, crossing);
    if (!landing || !landing->refusal.empty()) return {};
    landing->source = from.sentence;
    for (const auto& [id, value] : expanded) {
        std::ostringstream equation;
        equation << display(id) << " = " << format(value);
        landing->definitions.push_back(equation.str());
    }
    landing->expandedDefinitions = std::move(expanded);
    if (!roundTripsToTop(from.sentence, {&*landing})) return {};
    return landing;
}

std::vector<PropertyLanding> RouteSearch::lower(const sva::Property& property) const {
    constexpr std::size_t top = -1;
    std::vector<PropertyLanding> landings;
    std::vector<std::size_t> above;  // the landing one step above each, or `top'
    std::vector<std::size_t> pending{top};
    std::vector<bool> reached(crossings.size(), false);
    while (!pending.empty()) {
        const auto here = pending.back();
        pending.pop_back();
        const Arrived from{property, here == top ? property.sentence : landings[here].sentence,
                           here != top && landings[here].abortDropped};

        for (std::size_t i = 0; i < crossings.size(); ++i) {
            const auto& crossing = crossings[i];
            if (reached[i] || (here != top && !inside(crossing.edge->instance, landings[here].edge->instance))) continue;
            auto landing = cross(from, crossing);
            if (!landing || !landing->refusal.empty())
                if (auto expanded = crossExpanded(from, crossing)) landing = std::move(expanded);
            if (!landing) continue;
            reached[i] = true;

            // Check the round trip through the whole route, not only this step.
            if (landing->refusal.empty()) {
                std::vector<const PropertyLanding*> hops{&*landing};
                for (auto hop = here; hop != top; hop = above[hop]) hops.push_back(&landings[hop]);
                if (!roundTripsToTop(property.sentence, hops))
                    landing->refusal = "arrives, but undoing the bindings does not give back the source";
                else
                    pending.push_back(landings.size());
            }
            if (here != top)
                landing->definitions.insert(landing->definitions.begin(), landings[here].definitions.begin(),
                                            landings[here].definitions.end());
            landings.push_back(std::move(*landing));
            above.push_back(here);
        }
    }
    return landings;
}

// Follow the only child that has the assertion whole and drives a signal of it.
std::vector<PropertyLanding> singlePath(std::vector<PropertyLanding> landings) {
    std::map<std::string, std::vector<PropertyLanding*>> children;
    for (auto& landing : landings)
        if (landing.refusal.empty()) children[landing.edge->parentInstance].push_back(&landing);
    std::vector<PropertyLanding> path;
    for (std::string parent;;) {
        const auto next = children.find(parent);
        if (next == children.end() || next->second.size() != 1 || next->second.front()->inputsOnly) return path;
        path.push_back(std::move(*next->second.front()));
        parent = path.back().edge->instance;
    }
}

}  // namespace

std::vector<PropertyLanding> lowerProperties(const sva::PropertySet& set, const std::vector<InstanceEdge>& edges,
                                             const std::map<irep_idt, irep_idt>& aliases,
                                             const symbolic::CombinationalDefinitions& definitions) {
    const RouteSearch search(edges, aliases, definitions);
    std::vector<PropertyLanding> result;
    for (const auto& property : set.properties) {
        auto landings = search.lower(property);
        if (!property.isAssumption && !property.isResetContract) landings = singlePath(std::move(landings));
        std::move(landings.begin(), landings.end(), std::back_inserter(result));
    }
    std::stable_sort(result.begin(), result.end(), [](const PropertyLanding& a, const PropertyLanding& b) {
        if (a.property != b.property) return a.property < b.property;
        if (a.edge->depth != b.edge->depth) return a.edge->depth < b.edge->depth;
        return a.edge->instance < b.edge->instance;
    });
    return result;
}

std::vector<PropertyLanding> copyToEqualPorts(const PropertyLanding& assumption) {
    std::map<exprt, std::vector<symbol_exprt>> inputs;
    for (const auto& binding : assumption.edge->bindings)
        if (!binding.isOutput && binding.kind == BindingKind::Whole && binding.parentExpr.id() == ID_symbol &&
            binding.port.type() == binding.parentExpr.type())
            inputs[binding.parentExpr].push_back(binding.port);

    const auto signals = sva::signals(assumption.sentence);
    const std::set<symbol_exprt> read(signals.begin(), signals.end());
    std::vector<PropertyLanding> copies;
    for (const auto& [parent, ports] : inputs)
        for (const auto& from : ports) {
            if (!read.count(from)) continue;
            for (const auto& to : ports) {
                // A port that the assumption already reads stays a separate signal.
                if (read.count(to)) continue;
                auto copy = assumption;
                copy.sentence = symbolic::substituteAtoms(assumption.sentence, {{from.get_identifier(), to}});
                if (symbolic::substituteAtoms(copy.sentence, {{to.get_identifier(), from}}) != assumption.sentence) continue;
                for (auto& [signal, port] : copy.bindings)
                    if (port == display(from.get_identifier())) port = display(to.get_identifier());
                copies.push_back(std::move(copy));
            }
        }
    return copies;
}

}  // namespace lowering
}  // namespace veval
