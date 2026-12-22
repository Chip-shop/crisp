#include "OutsideDrivers.h"

#include "frontend/rtl/ElaboratedDesign.h"

#include <ebmc/transition_system.h>
#include <util/std_expr.h>

#include <unordered_map>

namespace veval {
namespace lowering {
namespace {

// An instance by its position in the edges, the top, or no scope for a constant.
using Scope = std::ptrdiff_t;
constexpr Scope top = -1, none = -2;

class Scopes {
public:
    explicit Scopes(const std::vector<InstanceEdge>& edges) : edges(edges) {
        for (std::size_t i = 0; i < edges.size(); ++i) instances.emplace(edges[i].instance, i);
        for (const auto& edge : edges) {
            const auto found = instances.find(edge.parentInstance);
            parents.push_back(found == instances.end() ? top : found->second);
        }
    }

    // The innermost instance that the signal is in.
    Scope of(const irep_idt& signal) {
        const auto [known, isNew] = signals.emplace(signal, top);
        if (!isNew) return known->second;
        auto name = frontend::displayName(id2string(signal));
        for (auto dot = name.rfind('.'); dot != std::string::npos; dot = name.rfind('.')) {
            name.resize(dot);
            if (const auto found = instances.find(name); found != instances.end()) return known->second = found->second;
        }
        return top;
    }
    Scope parent(Scope scope) const { return parents[scope]; }
    // The innermost instance around both.
    Scope common(Scope a, Scope b) const {
        if (a == none) return b;
        if (b == none) return a;
        while (a != b) {
            const auto depth = [&](Scope scope) { return scope == top ? 0 : edges[scope].depth; };
            (depth(a) >= depth(b) ? a : b) = parent(depth(a) >= depth(b) ? a : b);
        }
        return a;
    }
    // The innermost instance around all signals of the expression. Expressions
    // share large parts, such as chains of array writes; visit each part once.
    Scope of(const exprt& root) {
        struct Frame {
            const exprt* node;
            std::size_t next = 0;
            Scope scope = none;
        };
        std::vector<Frame> frames{{&root}};
        for (;;) {
            auto& frame = frames.back();
            const auto& operands = frame.node->operands();
            if (frame.node->id() == ID_symbol || frame.node->id() == ID_next_symbol) {
                frame.scope = of(frame.node->get(ID_identifier));
            } else if (const auto known = parts.find(&frame.node->read()); known != parts.end()) {
                frame.scope = known->second;
            } else if (frame.next < operands.size() && frame.scope != top) {
                frames.push_back({&operands[frame.next++]});
                continue;
            } else if (!operands.empty()) {
                parts.emplace(&frame.node->read(), frame.scope);
            }
            const auto scope = frame.scope;
            frames.pop_back();
            if (frames.empty()) return scope;
            frames.back().scope = common(frames.back().scope, scope);
        }
    }

private:
    const std::vector<InstanceEdge>& edges;
    std::map<std::string, Scope> instances;
    std::vector<Scope> parents;
    std::unordered_map<irep_idt, Scope, irep_id_hash> signals;
    std::unordered_map<const void*, Scope> parts;
};

}  // namespace

void findOutsideDrivers(const transition_systemt& system, std::vector<InstanceEdge>& edges) {
    Scopes scopes(edges);
    std::vector<const exprt*> pending{&system.trans_expr.invar(), &system.trans_expr.trans()};
    while (!pending.empty()) {
        const auto& relation = *pending.back();
        pending.pop_back();
        if (relation.id() == ID_and)
            for (const auto& op : relation.operands()) pending.push_back(&op);
        if (relation.id() != ID_equal) continue;

        // EBMC writes `driven == value'.
        const auto* driven = &to_equal_expr(relation).lhs();
        while (driven->id() == ID_member || driven->id() == ID_index || driven->id() == ID_extractbit ||
               driven->id() == ID_extractbits || driven->id() == ID_typecast)
            driven = &driven->operands()[0];
        if (driven->id() != ID_symbol && driven->id() != ID_next_symbol) continue;
        const auto signal = driven->get(ID_identifier);
        const auto owner = scopes.of(signal);
        if (owner == top) continue;
        const auto name = frontend::displayName(id2string(signal));
        const auto shared = scopes.common(owner, scopes.of(to_equal_expr(relation).rhs()));
        const bool isPort = edges[owner].ports.count(name.substr(edges[owner].instance.size() + 1)) != 0;
        for (auto scope = owner; scope != shared; scope = scopes.parent(scope))
            if (scope != owner || !isPort) edges[scope].outsideDriven = name;
    }
}

}  // namespace lowering
}  // namespace veval
