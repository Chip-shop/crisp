#include "ExpressionPrinter.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_types.h>
#include <util/simplify_expr.h>
#include <util/symbol_table.h>
#include <util/namespace.h>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <sstream>
#include <iomanip>
#include <string_view>
#include <stdexcept>

namespace veval {
namespace frontend {
// The declared index of a constant, in-bounds unpacked-array element.
static std::optional<mp_integer> staticArrayElement(const exprt& expression) {
    if (expression.id() != ID_index || expression.operands().size() != 2 ||
        expression.operands()[0].type().id() != ID_array) return {};
    const auto& array = to_verilog_array_type(expression.operands()[0].type());
    if (!array.is_unpacked()) return {};
    // Only constant expressions are admitted. Symbolic selectors stay refused.
    const auto hasSymbol = [](const exprt& e, const auto& self) -> bool {
        if (e.id() == ID_symbol) return true;
        for (const auto& op : e.operands()) if (self(op, self)) return true;
        return false;
    };
    if (hasSymbol(expression.operands()[1], hasSymbol)) return {};
    symbol_tablet empty;
    namespacet ns(empty);
    const auto folded = simplify_expr(expression.operands()[1], ns);
    auto index = numeric_cast<mp_integer>(folded);
    if (!index || *index < 0 || *index >= array.size_int()) return {};
    // Compute in unbounded integers: size 8 cannot fit a three-bit index type.
    return array.increasing() ? array.offset() + *index : array.offset() + array.size_int() - 1 - *index;
}

exprt prepareTypedPrint(exprt expression) {
    // An explicit CBMC array literal prints as a SystemVerilog concatenation
    // `{e0, e1, ...}`, which cannot be indexed by element (a bit select on it
    // reads one bit of the flattened vector). Lower `array_exprt[i]` directly
    // to its zero-based element selection before declared-index rewriting.
    if (expression.id() == ID_index && expression.operands().size() == 2 &&
        expression.operands()[0].id() == ID_array &&
        !expression.operands()[0].operands().empty()) {
        const auto& elems = expression.operands()[0].operands();
        const auto& idx = expression.operands()[1];
        if (std::all_of(elems.begin() + 1, elems.end(),
                        [&](const exprt& e) { return e == elems.front(); }))
            return prepareTypedPrint(elems.front());
        symbol_tablet empty;
        namespacet ns(empty);
        if (const auto k = numeric_cast<mp_integer>(simplify_expr(idx, ns));
            k && *k >= 0 && *k < elems.size())
            return prepareTypedPrint(elems[numeric_cast_v<std::size_t>(*k)]);
        const auto& idxType = idx.type();
        if (idxType.id() == ID_bool && elems.size() >= 2)
            return prepareTypedPrint(if_exprt{idx, elems[1], elems[0]});
        if (idxType.id() == ID_integer || can_cast_type<bitvector_typet>(idxType)) {
            std::optional<mp_integer> maxIdx;
            if (can_cast_type<bitvector_typet>(idxType)) {
                const auto w = to_bitvector_type(idxType).get_width();
                maxIdx = (idxType.id() == ID_signedbv)
                    ? (w > 1 ? power(2, w - 1) - 1 : mp_integer{0})
                    : (power(2, w) - 1);
            }
            exprt mux = elems.back();
            for (std::size_t i = elems.size() - 1; i-- > 0;) {
                if (maxIdx && mp_integer{i} > *maxIdx) continue;
                mux = if_exprt{equal_exprt{idx, from_integer(i, idxType)}, elems[i], std::move(mux)};
            }
            return prepareTypedPrint(std::move(mux));
        }
    }
    // Decode before cast rendering introduces printer-only explicit casts.
    const auto element = staticArrayElement(expression);
    // A select into an unpacked array declared descending or with an offset,
    // or into a packed array with an offset: the lowered index is zero-based
    // (from the low bound of a packed array), the printed select is read
    // against the declared range. `md[i]' over md[3:0] printed as
    // `md[2'b00 + 2'b00 - 2'b01 - i]', another element. Vector ports are
    // declared [W-1:0], so bit positions already read as declared.
    std::optional<exprt> declaredIndex;
    if (!element && expression.id() == ID_index && expression.operands().size() == 2 &&
        expression.operands()[0].type().id() == ID_array) {
        const auto& array = to_verilog_array_type(expression.operands()[0].type());
        // [0:N-1] (and `[N]') already reads zero-based; leave it as it was.
        const bool reversed = array.is_unpacked() && !array.increasing();
        if (array.offset() != 0 || reversed) {
            // The lowered index wraps at its own width (`2'b00 - 2'b01 - i');
            // a size cast keeps that before it meets the integer arithmetic.
            exprt lowered = expression.operands()[1];
            if (can_cast_type<bitvector_typet>(lowered.type()))
                lowered = verilog_explicit_size_cast_exprt{
                    from_integer(to_bitvector_type(lowered.type()).get_width(), integer_typet{}),
                    lowered, unsignedbv_typet{to_bitvector_type(lowered.type()).get_width()}};
            const mp_integer offset = array.offset();
            const mp_integer last = offset + array.size_int() - 1;
            declaredIndex = reversed
                ? static_cast<exprt>(minus_exprt{from_integer(last, integer_typet{}), lowered})
                : static_cast<exprt>(plus_exprt{from_integer(offset, integer_typet{}), lowered});
        }
    }
    for (auto& operand : expression.operands())
        operand = prepareTypedPrint(std::move(operand));
    if (expression.id() == ID_concatenation) {
        for (auto& operand : expression.operands()) {
            if (operand.id() != ID_if ||
                !can_cast_type<bitvector_typet>(operand.type())) continue;
            // Yosys' Verilog frontend can size a conditional from the operand
            // inside a branch's narrowing cast. In {sign, c ? 6'b0 : 6'(x32),
            // fraction5}, that moves sign above bit 11 and truncates it. A
            // re-read pure function may have lost its redundant outer cast;
            // retain the typed width at this self-determined concat boundary.
            const auto type = operand.type();
            operand = verilog_explicit_size_cast_exprt{
                from_integer(to_bitvector_type(type).get_width(), integer_typet{}),
                operand, type};
            operand = verilog_explicit_signing_cast_exprt{operand, type};
        }
    }
    if (element) {
        return verilog_bit_select_exprt{expression.operands()[0],
            from_integer(*element, integer_typet{}), expression.type()};
    }
    if (declaredIndex) {
        return verilog_bit_select_exprt{expression.operands()[0],
            prepareTypedPrint(*declaredIndex), expression.type()};
    }
    if (expression.id() != ID_typecast) return expression;
    auto operand = to_typecast_expr(expression).op();
    const auto& target = expression.type();
    const bool sourceBoolean = operand.type().id() == ID_bool;
    if (!can_cast_type<bitvector_typet>(target) ||
        (!sourceBoolean && !can_cast_type<bitvector_typet>(operand.type()))) return expression;
    const auto width = to_bitvector_type(target).get_width();
    const auto sourceWidth = sourceBoolean ? 1 : to_bitvector_type(operand.type()).get_width();
    const bool sourceSigned = operand.type().id() == ID_signedbv;
    if (width != sourceWidth) {
        typet intermediate = sourceSigned
            ? static_cast<typet>(signedbv_typet{width})
            : static_cast<typet>(unsignedbv_typet{width});
        // The operand of a cast is self-determined (1800-2017 11.6.1), but Yosys
        // widens an operator there to the size of the cast and keeps, say, a
        // carry. Seal the width of an operator before it is extended.
        const auto id = operand.id();
        if (width > sourceWidth && !sourceBoolean && !operand.operands().empty() &&
            id != ID_concatenation && id != ID_extractbits && id != ID_index && id != ID_member &&
            id != ID_function_call && id != ID_verilog_bit_select &&
            id != ID_verilog_explicit_size_cast && id != ID_verilog_explicit_signing_cast)
            operand = verilog_explicit_signing_cast_exprt{
                verilog_explicit_size_cast_exprt{
                    from_integer(sourceWidth, integer_typet{}), operand, operand.type()}, operand.type()};
        operand = verilog_explicit_size_cast_exprt{
            from_integer(width, integer_typet{}), operand, intermediate};
    }
    if ((target.id() == ID_signedbv) != sourceSigned)
        operand = verilog_explicit_signing_cast_exprt{operand, target};
    return operand;
}

void VerilogTypePrinter::indexTypes() {
    if (indexed) return;
    indexed = true;
    for (const auto& [id, symbol] : ns.get_symbol_table().symbols) {
        if (!symbol.is_type) continue;
        if (symbol.type.get(ID_C_verilog_type) == ID_verilog_enum)
            enumTypedefs[symbol.type.get(ID_C_identifier)].push_back(&symbol);
        else if (symbol.type.id() == ID_struct || symbol.type.id() == ID_union)
            aggregateTypedefs[make_two_valued(symbol.type)].push_back(&symbol);
    }
}

namespace {
std::string typeScope(const std::string& id) {
    constexpr std::string_view prefix = "Verilog::";
    return id.compare(0, prefix.size(), prefix) == 0
        ? id.substr(prefix.size()) : id;
}

std::string dimension(const mp_integer& low, const mp_integer& size, bool increasing) {
    const auto high = low + size - 1;
        return "[" + integer2string(increasing ? low : high) + ":" +
           integer2string(increasing ? high : low) + "]";
}

// A port's type carries the use-site location. The fields still refer to
// their definitions and distinguish nominal types with the same layout.
bool sameDeclaration(const typet& port, const typet& alias) {
    const auto& actual = to_struct_union_type(port).components();
    const auto& declared = to_struct_union_type(alias).components();
    return !actual.empty() && std::equal(
        actual.begin(), actual.end(), declared.begin(), declared.end(),
        [](const auto& a, const auto& b) {
            return !a.source_location().is_nil() &&
                   a.source_location().get_file() == b.source_location().get_file() &&
                   a.source_location().get_line() == b.source_location().get_line();
        });
}
} // namespace

std::optional<VerilogTypeDeclaration> VerilogTypePrinter::spelling(const typet& original) {
    const typet* type = &original;
    std::string packed, unpacked;
    while (type->id() == ID_array) {
        const auto& array = to_verilog_array_type(*type);
        if (array.is_unpacked())
            unpacked += dimension(array.offset(), array.size_int(), array.increasing());
        else
            packed += " " + dimension(array.offset(), array.size_int(), array.increasing());
        type = &array.element_type();
    }

    VerilogTypeDeclaration result;
    result.suffix = std::move(unpacked);
    if (type->id() == ID_struct || type->id() == ID_union ||
        type->get(ID_C_verilog_type) == ID_verilog_enum) {
        indexTypes();
        // Structs and enums need the original typedef. A fresh declaration
        // may be a different SystemVerilog type even with the same layout.
        const std::vector<const symbolt*>* candidates = nullptr;
        if (type->get(ID_C_verilog_type) == ID_verilog_enum) {
            const auto found = enumTypedefs.find(type->get(ID_C_identifier));
            if (found != enumTypedefs.end()) candidates = &found->second;
        } else {
            const auto found = aggregateTypedefs.find(make_two_valued(*type));
            if (found != aggregateTypedefs.end()) candidates = &found->second;
        }
        if (!candidates) return {};
        std::set<std::string> accessible;
        for (const auto* symbol : *candidates) {
            const auto full = typeScope(id2string(symbol->name));
            const auto separator = full.find("::");
            if (separator == std::string::npos || full.find('.') != std::string::npos ||
                full.find("::", separator + 2) != std::string::npos)
                continue;
            if (type->get(ID_C_verilog_type) != ID_verilog_enum &&
                !sameDeclaration(*type, symbol->type))
                continue;
            accessible.insert(full);
        }
        if (accessible.empty()) return {};
        result.prefix = *accessible.begin() + packed;
        return result;
    }

    if (type->id() != ID_bool && type->id() != ID_unsignedbv &&
        type->id() != ID_signedbv && type->id() != ID_verilog_unsignedbv &&
        type->id() != ID_verilog_signedbv)
        return {};
    result.prefix = is_four_state_vector(*type) ? "logic" : "bit";
    if (type->id() == ID_signedbv || type->id() == ID_verilog_signedbv)
        result.prefix += " signed";
    result.prefix += packed;
    if (type->id() != ID_bool) {
        const auto& vector = to_verilog_vector_type(*type);
        if (vector.get_width() > 1 || !vector.get(ID_C_offset).empty())
            result.prefix += " " + dimension(vector.offset(), vector.get_width(), vector.increasing());
    }
    return result;
}

// EBMC inlines a function, so its updates also appear in the property itself.
static void refuseAggregateUpdate(const exprt& expression) {
    expression.visit_pre([](const exprt& part) {
        if ((part.id() == ID_with &&
             (part.type().id() == ID_array || part.type().id() == ID_struct ||
              part.type().id() == ID_union)) || part.id() == ID_array_of)
            throw FunctionPrintError(
                "the pure function contains an aggregate update or fill without a printable expression");
    });
}

FunctionPrint prepareFunctionPrint(exprt expression, const namespacet& ns) {
    FunctionPrint out;
    VerilogTypePrinter types(ns);
    auto type = [&](const typet& t) -> VerilogTypeDeclaration {
        if (t.id() == ID_bool) return {"logic", {}};
        if (can_cast_type<bitvector_typet>(t))
            return {std::string("logic ") + (t.id() == ID_signedbv ? "signed " : "") +
                "[" + std::to_string(to_bitvector_type(t).get_width() - 1) + ":0]", {}};
        auto declaration = types.spelling(t);
        if (!declaration)
            throw FunctionPrintError("a pure function value has no usable SystemVerilog type declaration (" +
                                     id2string(t.id()) + ")");
        return *declaration;
    };
    using Parameters = std::vector<std::pair<std::string, VerilogTypeDeclaration>>;
    const auto emit = [&](const std::string& prefix, const typet& result,
                          const Parameters& parameters, const std::string& decls,
                          const std::string& statements, const std::string& returned,
                          exprt::operandst args) {
        const auto resultType = type(result);
        auto signature = resultType.prefix + resultType.suffix;
        for (std::size_t i = 0; i < parameters.size(); ++i) {
            const auto& [name, declaration] = parameters[i];
            signature += (i == 0 ? "" : ", ") + std::string("input ") + declaration.declare(name);
        }
        signature += decls + statements + returned;
        std::uint64_t hash = 14695981039346656037ULL;
        for (unsigned char c : signature) {
            hash ^= c;
            hash *= 1099511628211ULL;
        }
        std::ostringstream name;
        name << prefix << std::hex << hash;
        const auto helper = name.str();

        auto returnType = resultType.prefix;
        std::string definition;
        // Unpacked arguments and results use named types. In particular, a
        // dimension after the function name is not part of its return type.
        if (!resultType.suffix.empty()) {
            returnType = helper + "_result_t";
            definition = "  typedef " + resultType.declare(returnType) + ";\n";
        }
        std::string formals;
        for (const auto& [id, declaration] : parameters) {
            if (!formals.empty()) formals += ", ";
            formals += "input ";
            if (declaration.suffix.empty()) {
                formals += declaration.declare(id);
            } else {
                const auto alias = helper + id + "_t";
                definition += "  typedef " + declaration.declare(alias) + ";\n";
                formals += alias + " " + id;
            }
        }
        definition += "  function automatic " + returnType + " " + helper + "(" +
                      formals + ");\n" + decls + "    begin\n" + statements + "    " +
                      helper + " = " + returned + ";\n    end\n  endfunction\n";
        auto found = out.definitions.emplace(helper, definition);
        if (!found.second && found.first->second != definition)
            throw std::runtime_error("pure function name collision");
        return exprt{ID_function_call, result,
                     {symbol_exprt{helper, typet{ID_code}},
                      exprt{ID_arguments, typet{}, std::move(args)}}};
    };
    std::function<exprt(exprt)> convert = [&](exprt e) -> exprt {
        if (e.id() != ID_let || !e.get_bool("#veval_sva_compact_function")) {
            for (auto &op : e.operands())
                op = convert(std::move(op));
            // SystemVerilog cannot index an unpacked function result
            // directly. Pass the whole result to a typed selector so its
            // declared index order and the caller's sampling are preserved.
            if (e.id() == ID_index) {
                const auto& select = to_index_expr(e);
                if (select.array().id() == ID_function_call &&
                    select.array().type().id() == ID_array &&
                    to_verilog_array_type(select.array().type()).is_unpacked()) {
                    const symbol_exprt array{"__cf_array", select.array().type()};
                    const symbol_exprt index{"__cf_index", select.index().type()};
                    const auto read = prepareTypedPrint(index_exprt{array, index, e.type()});
                    return emit("__cf_element_", e.type(),
                        {{"__cf_array", type(array.type())}, {"__cf_index", type(index.type())}},
                        {}, {}, veval::frontend::productExpression(read, ns),
                        {select.array(), select.index()});
                }
            }
            return e;
        }
        std::vector<std::pair<symbol_exprt, exprt>> bindings;
        auto body = e;
        while (body.id() == ID_let) {
            const auto &let = to_let_expr(body);
            bindings.emplace_back(let.symbol(), let.value());
            body = let.where();
        }
        std::map<irep_idt, symbol_exprt> inputs;
        // Sampled-value calls are evaluated in the assertion's clocking
        // context, never in a combinational helper function. Other supported
        // sampled functions ($rose/$fell/$stable/$changed) have already been
        // lowered to expressions containing verilog_past at this boundary.
        std::map<exprt, symbol_exprt> sampled;
        std::function<void(const exprt &)> collect = [&](const exprt &n) {
            if (n.id() == ID_verilog_past) {
                sampled.emplace(n, symbol_exprt{"", n.type()});
                return;
            }
            if (n.id() == ID_symbol && !n.get_bool("#veval_sva_function_local"))
                inputs.emplace(n.get(ID_identifier), to_symbol_expr(n));
            for (const auto &op : n.operands())
                collect(op);
        };
        collect(e);
        std::map<irep_idt, symbol_exprt> rename;
        exprt::operandst args;
        Parameters parameters;
        std::string decls, statements;
        for (const auto &[id, s] : inputs) {
            auto name = "__cf_arg_" + std::to_string(args.size());
            rename.emplace(id, symbol_exprt{name, s.type()});
            args.push_back(s);
            parameters.emplace_back(name, type(s.type()));
        }
        for (auto &[sample, parameter] : sampled) {
            // A sampled value depending on a local defined inside this
            // helper cannot be moved outside its lexical scope.
            // It may define locals of its own.
            std::set<irep_idt> own;
            sample.visit_pre([&](const exprt &v) {
                if (v.id() == ID_let) own.insert(to_let_expr(v).symbol().identifier());
            });
            sample.visit_pre([&](const exprt &v) {
                if (v.id() == ID_symbol && !own.count(v.get(ID_identifier)))
                    for (const auto &binding : bindings)
                        if (v.get(ID_identifier) == binding.first.identifier())
                            throw FunctionPrintError("a sampled function argument depends on a function-local binding");
            });
            const auto name = "__cf_arg_" + std::to_string(args.size());
            parameter = symbol_exprt{name, sample.type()};
            args.push_back(convert(sample));
            parameters.emplace_back(name, type(sample.type()));
        }
        for (std::size_t i = 0; i < bindings.size(); ++i) {
            const auto &s = bindings[i].first;
            auto name = "__cf_value_" + std::to_string(i);
            rename.emplace(s.identifier(), symbol_exprt{name, s.type()});
            decls += "    " + type(s.type()).declare(name) + ";\n";
        }
        std::function<exprt(exprt)> replace = [&](exprt v) -> exprt {
                if (v.id() == ID_verilog_past)
                    return sampled.at(v);
                if (v.id() == ID_symbol) {
                    auto found = rename.find(v.get(ID_identifier));
                    if (found != rename.end())
                        v = found->second;
                }
                for (auto &op : v.operands()) op = replace(std::move(op));
                return v;
        };
        auto print = [&](exprt n) {
            n = replace(std::move(n));
            refuseAggregateUpdate(n);
            return veval::frontend::productExpression(prepareTypedPrint(std::move(n)), ns);
        };
        for (const auto &[s, value] : bindings)
            statements += "    " + id2string(rename.at(s.identifier()).identifier()) + " = " +
                          print(value) + ";\n";
        return emit("__cf_function_", e.type(), parameters, decls, statements,
                    print(body), std::move(args));
    };
    out.expression = convert(std::move(expression));
    refuseAggregateUpdate(out.expression);
    return out;
}
} // namespace frontend
} // namespace veval
