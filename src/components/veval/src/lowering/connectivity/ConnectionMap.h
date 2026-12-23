// Port bindings recovered from elaborated invariant equalities.
// Lowering uses them to re-express parent signals in each child instance.

#ifndef VEVAL_LOWERING_CONNECTIONMAP_H
#define VEVAL_LOWERING_CONNECTIONMAP_H

#include "lowering/Symbolic/SignalAliases.h"
#include "util/verilog/ExpressionPrinter.h"

#include <util/std_expr.h>

#include <map>
#include <optional>
#include <string>
#include <utility>
#include <set>
#include <vector>

class namespacet;
class transition_systemt;

namespace veval {
namespace lowering {

// How much of the parent's side a child port sees.
enum class BindingKind {
    Whole,     // `.p(sig)` — transports unchanged
    Partial,   // `.p(sig[3:0])`, a concatenation — transports over those bits
    Constant,  // `.p(1'b0)` — the property simplifies
    Computed,  // `.p(a & b)` — no direct binding substitution
};

struct PortBinding {
    PortBinding(symbol_exprt _port, exprt _parentExpr, bool _isOutput,
                BindingKind _kind)
        : port(std::move(_port)),
          parentExpr(std::move(_parentExpr)),
          isOutput(_isOutput),
          kind(_kind) {}

    // Hierarchical name of the child's port, e.g. `top.u_c0.valid`.
    symbol_exprt port;
    // What the parent binds it to.
    exprt parentExpr;
    // True when the port drives the parent, false when the parent drives it.
    bool isOutput;
    BindingKind kind;
};

// A whole constant input or a contiguous constant bit range of an input.
// Ranges use zero-based packed bit positions, as do generated product ports.
struct ConstantBinding {
    symbol_exprt port;
    exprt value;
    std::optional<std::pair<std::size_t, std::size_t>> slice; // low bit, width
    exprt subject() const;
    std::string localName() const;
};

struct InstanceEdge {
    // Hierarchical name of the instance, e.g. `top.u_c0`.
    std::string instance;
    // Enclosing module instance, empty directly below the design top.
    // Escaped dots and generate scopes do not count as module boundaries.
    std::string parentInstance;
    std::size_t depth = 1;
    // Original module name, before per-instance elaboration.
    std::string module;
    std::vector<PortBinding> bindings;

    // Actual parameter values as decimal strings, and types, for standalone
    // elaboration. Excludes localparams, which cannot appear in a #(...) override.
    std::vector<std::pair<std::string, std::string>> parameters;

    // Declared port names; bindings may also contain internal assignments.
    std::set<std::string> ports;

    // A signal inside that the design drives from outside; empty if none.
    std::string outsideDriven;

    // Local-product declarations use these spellings for non-flat port types.
    std::map<std::string, frontend::VerilogTypeDeclaration> productPortTypes;
    std::string productPortError;
};

// One edge per elaborated module instance below the design top.
std::vector<InstanceEdge> connectionMap(const transition_systemt&);

// The constants on this instance's own inputs, after the width and sign
// conversion of the connection. Only wiring is read, never a value's meaning.
std::vector<ConstantBinding> constantInputBindings(const InstanceEdge&, const namespacet&);

}  // namespace lowering
}  // namespace veval

#endif  // VEVAL_LOWERING_CONNECTIONMAP_H
