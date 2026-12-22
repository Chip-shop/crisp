#include "PortEquations.h"

#include <ebmc/transition_system.h>
#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>
#include <verilog/verilog_bits.h>

#include <map>
#include <optional>
#include <vector>

namespace veval::frontend {
namespace {

using Path = std::vector<mp_integer>;

// The variable and the constant element that an expression names.
const symbol_exprt* element(const exprt& e, Path& path) {
    if (e.id() == ID_symbol) return &to_symbol_expr(e);
    if (e.id() != ID_index) return nullptr;
    const auto index = numeric_cast<mp_integer>(to_index_expr(e).index());
    const auto* symbol = element(to_index_expr(e).array(), path);
    if (!symbol || !index) return nullptr;
    path.push_back(*index);
    return symbol;
}

using Elements = std::map<Path, exprt>;

// The value of an array whose elements at and below `path` are all known.
std::optional<exprt> assemble(const typet& type, Path& path, const Elements& elements) {
    if (const auto found = elements.find(path); found != elements.end()) return found->second;
    if (type.id() != ID_array) return {};
    const auto& array = to_array_type(type);
    const auto size = numeric_cast<mp_integer>(array.size());
    if (!size || *size < 1 || elements.lower_bound(path) == elements.end()) return {};
    exprt::operandst values;
    for (mp_integer i = 0; i < *size; ++i) {
        path.push_back(i);
        auto value = assemble(array.element_type(), path, elements);
        path.pop_back();
        if (!value) return {};
        values.push_back(std::move(*value));
    }
    array_exprt value{std::move(values), array};
    if (const auto* source = copiedAggregate(value)) return *source;
    return value;
}

void conjuncts(const exprt& e, exprt::operandst& into) {
    if (e.id() != ID_and) { into.push_back(e); return; }
    for (const auto& op : e.operands()) conjuncts(op, into);
}

} // namespace

const exprt* copiedAggregate(const exprt& value) {
    if (value.id() != ID_array && value.id() != ID_struct) return nullptr;
    const exprt* source = nullptr;
    std::size_t position = 0;
    for (const auto& op : value.operands()) {
        const auto* read = &op;
        if (read->id() == ID_extractbits && read->type() == read->operands()[0].type()) read = &read->operands()[0];
        const exprt* from = nullptr;
        if (value.id() == ID_array) {
            if (read->id() == ID_index && numeric_cast<mp_integer>(to_index_expr(*read).index()) == mp_integer{position})
                from = &to_index_expr(*read).array();
        } else if (read->id() == ID_member &&
                   to_member_expr(*read).get_component_name() ==
                       to_struct_type(value.type()).components()[position].get_name()) {
            from = &to_member_expr(*read).struct_op();
        }
        if (!from || (source && *source != *from)) return nullptr;
        source = from;
        ++position;
    }
    return source && source->type() == value.type() ? source : nullptr;
}

void restorePortEquations(transition_systemt& system) {
    exprt::operandst equations, others;
    conjuncts(system.trans_expr.invar(), equations);
    const auto port = [&](const irep_idt& name) {
        const auto* symbol = system.symbol_table.lookup(name);
        return symbol && (symbol->is_input || symbol->is_output) ? symbol : nullptr;
    };

    struct Parts { symbol_exprt port; Elements input, output; };
    std::map<irep_idt, Parts> ports;
    for (const auto& e : equations) {
        if (e.id() == ID_equal) {
            const auto& equality = to_equal_expr(e);
            const auto take = [&](const exprt& side, const exprt& other, bool output) {
                Path path;
                const auto* symbol = element(side, path);
                if (!symbol || path.empty()) return;
                const auto* declared = port(symbol->identifier());
                if (!declared || (output ? !declared->is_output : !declared->is_input)) return;
                auto& parts = ports.try_emplace(symbol->identifier(), Parts{*symbol, {}, {}}).first->second;
                (output ? parts.output : parts.input).emplace(std::move(path), other);
            };
            take(equality.lhs(), equality.rhs(), false);
            take(equality.rhs(), equality.lhs(), true);
            if (equality.lhs().id() == ID_symbol) {
                if (const auto* source = copiedAggregate(equality.rhs()))
                    others.push_back(equal_exprt{equality.lhs(), *source});
                // Instance outputs inside the definition of one wire.
                const exprt* value = &equality.rhs();
                while (value->id() == ID_typecast && verilog_bits_opt(value->type()) &&
                       verilog_bits_opt(value->type()) == verilog_bits_opt(to_typecast_expr(*value).op().type()))
                    value = &to_typecast_expr(*value).op();
                if (value->id() == ID_concatenation) {
                    mp_integer low = 0;
                    for (auto it = value->operands().rbegin(); it != value->operands().rend(); ++it) {
                        const auto width = verilog_bits_opt(it->type());
                        if (!width) break;
                        const auto* declared = it->id() == ID_symbol ? port(to_symbol_expr(*it).identifier()) : nullptr;
                        if (declared && declared->is_output) {
                            const auto bits = numeric_cast_v<std::size_t>(*width);
                            exprt slice = it->type().id() == ID_bool
                                ? exprt{extractbit_exprt{equality.lhs(), from_integer(low, integer_typet{})}}
                                : exprt{extractbits_exprt{equality.lhs(), from_integer(low, integer_typet{}),
                                                          unsignedbv_typet{bits}}};
                            others.push_back(equal_exprt{typecast_exprt::conditional_cast(slice, it->type()), *it});
                        }
                        low += *width;
                    }
                }
            }
        }
    }
    for (const auto& [name, parts] : ports) {
        Path path;
        if (const auto value = assemble(parts.port.type(), path, parts.input))
            others.push_back(equal_exprt{parts.port, *value});
        if (const auto value = assemble(parts.port.type(), path, parts.output))
            others.push_back(equal_exprt{*value, parts.port});
    }
    if (others.empty()) return;
    equations.insert(equations.end(), others.begin(), others.end());
    system.trans_expr.invar() = conjunction(equations);
}

} // namespace veval::frontend
