#include "ConnectionMap.h"

#include "frontend/rtl/ElaboratedDesign.h"
#include "util/verilog/ExpressionPrinter.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>

#include <verilog/verilog_bits.h>
#include <verilog/verilog_types.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <ebmc/transition_system.h>

#include <functional>
#include <algorithm>
#include <map>
#include <optional>
#include <unordered_set>

namespace veval {
namespace lowering {

namespace {
// What a #(...) override passes to give the parameter its value, if veval can write it.
std::optional<std::string> parameterText(const symbolt& symbol, frontend::VerilogTypePrinter& types) {
    if (symbol.is_type) {
        const auto type = types.spelling(symbol.type);
        return type && type->suffix.empty() ? std::optional(type->prefix) : std::nullopt;
    }
    if (symbol.value == true || symbol.value == false) return symbol.value == true ? "1" : "0"; // one bit
    const auto value = numeric_cast<mp_integer>(symbol.value);
    return value ? std::optional(integer2string(*value)) : std::nullopt;
}

std::size_t packedWidth(const typet& t) {
    if (t.id() == ID_bool) return 1;
    return can_cast_type<bitvector_typet>(t) ? to_bitvector_type(t).get_width() : 0;
}

// -1 means unconstrained. Only wiring constructs are inspected: arithmetic
// and arbitrary expressions remain unknown, even if they could be simplified.
std::vector<int> constantBits(const exprt& e) {
    std::vector<int> result(packedWidth(e.type()), -1);
    if (result.empty()) return result;
    if (e.is_constant()) {
        const auto n = numeric_cast<mp_integer>(e);
        if (n) {
            const auto binary = integer2binary(*n, result.size());
            for (std::size_t i=0; i<result.size(); ++i)
                result[i] = binary[result.size()-1-i]-'0';
        }
    } else if (e.id() == ID_typecast && e.operands().size() == 1) {
        const auto& op = e.operands()[0];
        const auto bits = constantBits(op);
        if (bits.empty()) return result;
        // Boolean conversion is nonzero testing, not truncation to bit zero.
        if (e.type().id() == ID_bool && bits.size() > 1) {
            if (std::find(bits.begin(), bits.end(), 1) != bits.end()) result[0]=1;
            else if (std::find(bits.begin(), bits.end(), -1) == bits.end()) result[0]=0;
            return result;
        }
        const int extension = op.type().id() == ID_signedbv ? bits.back() : 0;
        for (std::size_t i=0; i<result.size(); ++i)
            result[i] = i<bits.size() ? bits[i] : extension;
    } else if (e.id() == ID_concatenation) {
        std::size_t offset=0;
        for (auto i=e.operands().rbegin(); i!=e.operands().rend(); ++i) {
            const auto bits = constantBits(*i);
            if (bits.empty()) return std::vector<int>(result.size(), -1);
            for (std::size_t k=0; k<bits.size() && offset+k<result.size(); ++k)
                result[offset+k]=bits[k];
            offset += bits.size();
        }
    } else if (e.id()==ID_replication && e.operands().size()==2) {
        const auto times=numeric_cast<mp_integer>(e.operands()[0]);
        const auto bits=constantBits(e.operands()[1]);
        if (times && *times>0 && !bits.empty() && *times*bits.size()==result.size())
            for (std::size_t i=0; i<result.size(); ++i) result[i]=bits[i%bits.size()];
    } else if ((e.id()==ID_extractbit || e.id()==ID_extractbits) && e.operands().size()==2) {
        const auto at = numeric_cast<mp_integer>(e.operands()[1]);
        const auto bits = constantBits(e.operands()[0]);
        if (at && *at>=0 && *at+result.size()<=bits.size()) {
            const auto low=at->to_ulong();
            std::copy_n(bits.begin()+low, result.size(), result.begin());
        }
    }
    return result;
}
}

exprt ConstantBinding::subject() const {
    if (!slice) return port;
    return extractbits_exprt{port, from_integer(slice->first, integer_typet{}),
                             unsignedbv_typet{slice->second}};
}
std::string ConstantBinding::localName() const {
    auto name=frontend::displayName(id2string(port.get_identifier()));
    name=name.substr(name.find_last_of('.')+1);
    if (slice) name += "["+std::to_string(slice->first+slice->second-1)+":"+
                          std::to_string(slice->first)+"]";
    return name;
}

static std::vector<ConstantBinding> constantBindingParts(const PortBinding& binding) {
    // Preserve the original whole-constant expression and printed spelling.
    if (binding.kind == BindingKind::Constant)
        return {{binding.port, binding.parentExpr, {}}};
    const auto width=packedWidth(binding.port.type());
    if (!width) return {};
    const auto value=typecast_exprt::conditional_cast(binding.parentExpr, binding.port.type());
    const auto bits=constantBits(value);
    std::vector<ConstantBinding> result;
    for (std::size_t low=0; low<bits.size();) {
        if (bits[low]<0) { ++low; continue; }
        auto high=low;
        mp_integer number=0, place=1;
        while (high<bits.size() && bits[high]>=0) {
            if (bits[high]) number+=place;
            place*=2; ++high;
        }
        const auto count=high-low;
        result.push_back({binding.port, from_integer(number, unsignedbv_typet{count}),
                          std::make_pair(low,count)});
        low=high;
    }
    return result;
}

// Filter to this instance's declared inputs; edges can also contain descendant bindings.
std::vector<ConstantBinding> constantInputBindings(const InstanceEdge& edge,
                                                   const namespacet& ns) {
    std::vector<ConstantBinding> bindings;
    std::set<irep_idt> seen;
    const auto prefix = edge.instance + '.';

    for (const auto& binding : edge.bindings) {
        if (binding.isOutput)
            continue;

        const auto id = binding.port.get_identifier();
        const auto shown = frontend::displayName(id2string(id));
        if (shown.compare(0, prefix.size(), prefix) != 0 ||
            shown.find('.', prefix.size()) != std::string::npos)
            continue;
        if (!seen.insert(id).second) continue;

        const symbolt* symbol = nullptr;
        if (ns.lookup(id, symbol) || !symbol->is_input) continue;
        const auto parts = constantBindingParts(binding);
        bindings.insert(bindings.end(), parts.begin(), parts.end());
    }
    return bindings;
}

namespace {

// What does the child port see of the parent's side?
BindingKind classify(const exprt& expr) {
    if (expr.id() == ID_symbol) return BindingKind::Whole;
    if (expr.is_constant()) return BindingKind::Constant;
    if (expr.id() == ID_typecast) return classify(to_typecast_expr(expr).op());

    // Selections and aggregates carry only the bits they name.
    if (expr.id() == ID_extractbit || expr.id() == ID_extractbits ||
        expr.id() == ID_index || expr.id() == ID_member ||
        expr.id() == ID_concatenation || expr.id() == ID_array ||
        expr.id() == ID_vector || expr.id() == ID_struct) {
        for (const auto& op : expr.operands())
            if (classify(op) == BindingKind::Computed)
                return BindingKind::Computed;
        return BindingKind::Partial;
    }

    return BindingKind::Computed;
}

void forEachConjunct(const exprt& expr,
                     const std::function<void(const exprt&)>& f) {
    if (expr.id() == ID_and) {
        for (const auto& op : expr.operands()) forEachConjunct(op, f);
    } else {
        f(expr);
    }
}

}  // namespace

std::vector<InstanceEdge> connectionMap(
    const transition_systemt& transitionSystem) {
    const auto& symbolTable = transitionSystem.symbol_table;
    const irep_idt top = transitionSystem.main_symbol->name;
    const auto symbolNames = symbolTable.sorted_symbol_names();

    // Elaboration puts descendant instance symbols in the top module's table.
    std::vector<InstanceEdge> result;
    std::map<std::string, std::string> enclosingScopes;

    for (const auto& identifier : symbolNames) {
        const auto& symbol = symbolTable.lookup_ref(identifier);
        if (symbol.type.id() != ID_verilog_module_instance) continue;
        if (symbol.module != top) continue;

        // Report the original module behind the `<instance>$module` copy.
        auto instanceModule = symbol.value.get(ID_module);

        // The design top itself has no per-instance copy and is not an edge.
        const std::string copySuffix = "$module";
        const auto& instanceModuleId = id2string(instanceModule);
        if (instanceModuleId.size() < copySuffix.size() ||
            instanceModuleId.compare(instanceModuleId.size() -
                                         copySuffix.size(),
                                     copySuffix.size(), copySuffix) != 0)
            continue;
        const auto* moduleSymbol = symbolTable.lookup(instanceModule);
        auto moduleName =
            moduleSymbol != nullptr && !moduleSymbol->pretty_name.empty()
                ? moduleSymbol->pretty_name
                : instanceModule;

        InstanceEdge edge;
        edge.instance = frontend::displayName(id2string(identifier));
        edge.module = frontend::displayName(id2string(moduleName));
        // Strip the complete base_name, including escaped dots. Generate
        // scopes are not module instances. Slang keeps the escape in the path.
        for (const auto& suffix : {"." + id2string(symbol.base_name), ".\\" + id2string(symbol.base_name) + " "})
            if (edge.instance.size() > suffix.size() &&
                edge.instance.compare(edge.instance.size() - suffix.size(), suffix.size(), suffix) == 0)
                enclosingScopes.emplace(edge.instance, edge.instance.substr(0, edge.instance.size() - suffix.size()));
        if (moduleSymbol != nullptr && moduleSymbol->type.id() == ID_module)
            for (const auto& port : to_module_type(moduleSymbol->type).ports()) {
                const auto name = frontend::displayName(id2string(port.identifier()));
                const auto local = name.substr(name.rfind('.') + 1);
                edge.ports.insert(local);
            }

        result.push_back(std::move(edge));
    }

    std::map<std::string, std::size_t> instances;
    for (std::size_t i = 0; i < result.size(); ++i)
        instances.emplace(result[i].instance, i);
    // Prefix parents sort before descendants, regardless of symbol-table order.
    for (const auto& [name, index] : instances) {
        auto scope = enclosingScopes.find(name);
        if (scope == enclosingScopes.end()) continue;
        auto parent = scope->second;
        while (!parent.empty() && instances.count(parent) == 0) {
            const auto dot = parent.rfind('.');
            parent = dot == std::string::npos ? std::string() : parent.substr(0, dot);
        }
        result[index].parentInstance = parent;
        if (!parent.empty()) result[index].depth = result[instances.at(parent)].depth + 1;
    }

    // Index parameters once, then find each instance's direct members by prefix.
    {
        std::vector<std::string> names;
        names.reserve(symbolTable.symbols.size());
        for (const auto& identifier : symbolNames) {
            const auto& symbol = symbolTable.lookup_ref(identifier);
            if (symbol.type.id() == ID_verilog_module_instance) continue;
            // Localparams, enum names and typedefs cannot appear in a #(...) override.
            if (!symbol.is_macro || symbol.is_file_local || (symbol.is_type && !symbol.is_parameter)) continue;
            names.push_back(frontend::displayName(id2string(identifier)));
        }
        std::sort(names.begin(), names.end());
        const namespacet ns(symbolTable);
        frontend::VerilogTypePrinter types(ns);

        for (auto& edge : result) {
            const auto prefix = edge.instance + '.';
            auto first = std::lower_bound(names.begin(), names.end(), prefix);

            for (auto it = first; it != names.end(); ++it) {
                if (it->compare(0, prefix.size(), prefix) != 0) break;

                auto member = it->substr(prefix.size());
                if (member.find('.') != std::string::npos) continue;

                const auto* symbol =
                    symbolTable.lookup("Verilog::$root." + *it);
                if (symbol == nullptr) continue;

                // Without its value here, the local check would be about another circuit.
                if (auto value = parameterText(*symbol, types))
                    edge.parameters.emplace_back(member, std::move(*value));
                else
                    edge.productPortError = "parameter " + member + " has a value that the local wrapper cannot state";
            }
        }
    }

    // Route invariant equalities to their owning instances in one pass.
    // Inputs are `port == value`; outputs are `value == port`.
    {
        forEachConjunct(
            transitionSystem.trans_expr.invar(),
            [&](const exprt& conjunct) {
                if (conjunct.id() != ID_equal) return;

                const auto& equality = to_equal_expr(conjunct);

                // Exact owner lookup: a neighbouring sorted key may be a sibling.
                auto owner = [&](const exprt& side) -> std::size_t {
                    if (side.id() != ID_symbol) return result.size();

                    auto shown = frontend::displayName(
                        id2string(to_symbol_expr(side).get_identifier()));

                    auto dot = shown.rfind('.');
                    if (dot == std::string::npos) return result.size();

                    auto found = instances.find(shown.substr(0, dot));
                    return found == instances.end() ? result.size()
                                                     : found->second;
                };

                // Both sides can contribute bindings to different edges.
                auto record = [&](exprt port, exprt parentSide,
                                  bool isOutput) {
                    // A same-width signedness cast is bitwise reversible:
                    // `net == (T_net) port` becomes `port == (T_port) net`.
                    if (port.id() == ID_typecast &&
                        to_typecast_expr(port).op().id() == ID_symbol) {
                        const auto& inner = to_typecast_expr(port).op();
                        auto bits = [](const typet& t) {
                            return t.id() == ID_unsignedbv || t.id() == ID_signedbv;
                        };
                        if (bits(inner.type()) && bits(port.type()) &&
                            to_bitvector_type(inner.type()).get_width() ==
                                to_bitvector_type(port.type()).get_width()) {
                            parentSide = typecast_exprt{parentSide, inner.type()};
                            exprt symbol = inner;
                            port = std::move(symbol);
                        }
                    }
                    auto index = owner(port);
                    if (index == result.size()) return;

                    // A nested instance's own handle is not a port.
                    const auto* portSymbol = symbolTable.lookup(
                        to_symbol_expr(port).get_identifier());
                    if (portSymbol != nullptr &&
                        portSymbol->type.id() == ID_verilog_module_instance)
                        return;

                    result[index].bindings.emplace_back(
                        to_symbol_expr(port), parentSide, isOutput,
                        classify(parentSide));
                };

                record(equality.lhs(), equality.rhs(), false);
                record(equality.rhs(), equality.lhs(), true);
            });
    }

    return result;
}

}  // namespace lowering
}  // namespace veval
