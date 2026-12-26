#include "SourceProperties.h"
#include "Properties.h"
#include "frontend/rtl/PortEquations.h"

#include <ebmc/transition_system.h>
#include <temporal-logic/temporal_logic.h>
#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/expr_util.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_lowering.h>

#include <algorithm>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <unordered_map>

namespace veval::sva {
namespace {

// Whether e is `a === c' or `a !== c' with a literal c free of X and Z. An X in
// a then makes a differ from c, as some two-valued a does, so ordinary equality
// covers the comparison.
bool comparesWithKnownLiteral(const exprt& e) {
    if (e.id() != ID_verilog_case_equality && e.id() != ID_verilog_case_inequality) return false;
    return std::any_of(e.operands().begin(), e.operands().end(), [](const exprt& op) {
        const auto& literal = skip_typecast(op);
        return (literal.is_constant() || literal.id() == ID_verilog_unbased_unsized_literal) &&
               id2string(literal.get(ID_value)).find_first_of("xXzZ?") == std::string::npos;
    });
}

// What a written condition uses that its lowered form no longer shows, also in
// the named properties and the functions it calls.
struct SourceScan {
    const symbol_tablet& source;
    std::string xzOperator;
    bool samplingArguments = false;
    std::set<irep_idt> functions;

    void visit(const exprt& e, bool isAbort = false) {
        if (e.id() == ID_sva_disable_iff) {
            visit(to_sva_disable_iff_expr(e).condition(), true);
            visit(to_sva_disable_iff_expr(e).property());
            return;
        }
        if (xzOperator.empty() && !(isAbort && comparesWithKnownLiteral(e))) xzOperator = xzConstruct(exprt{e.id()});
        if (e.id() == ID_sva_sequence_property_instance)
            visit(to_sva_sequence_property_instance_expr(e).declaration().cond());
        if (e.id() == ID_function_call) {
            const auto& call = to_function_call_expr(e);
            if (call.is_system_function_call()) {
                const auto name = to_verilog_identifier_expr(call.function()).base_name();
                samplingArguments |= call.arguments().size() > (name == "$past" ? 2u : 1u) &&
                    (name == "$past" || name == "$stable" || name == "$changed" || name == "$rose" || name == "$fell");
            } else if (const auto id = call.function().get(ID_identifier); functions.insert(id).second) {
                if (const auto* function = source.lookup(id)) visit(function->value);
            }
        }
        for (const auto& op : e.operands()) visit(op, isAbort);
    }
};

// Assertion local variables become symbols that a product can declare. EBMC
// writes the initializers as match items at the start of the attempt; turn
// those back into declarations around the body.
exprt declareLocals(exprt e, std::set<irep_idt>& declared) {
    const auto local = [](const exprt& variable) {
        symbol_exprt symbol{variable.get(ID_identifier), variable.type()};
        symbol.set("#veval_sva_local", true);
        symbol.set("#veval_sva_local_name", variable.get(ID_base_name));
        return symbol;
    };
    if (e.id() == ID_sva_local) return local(e);
    const auto initialized = [](const exprt& start) {
        return start.id() == ID_sva_sequence_match_items &&
               (start.get_bool(ID_initial) ||
                (start.operands()[0].id() == ID_sva_boolean && start.operands()[0].operands()[0] == true));
    };
    const bool property = e.id() == ID_sva_overlapped_implication && initialized(e.operands()[0]);
    if (property || (e.get_bool(ID_initial) && initialized(e))) {
        exprt declarations{"#veval_sva_declarations"};
        const exprt start = property ? e.operands()[0] : e;
        for (const auto& item : start.operands()[1].operands()) {
            const auto& variable = item.operands()[0];
            declared.insert(variable.get(ID_identifier));
            declarations.add_to_operands(exprt{"#veval_sva_declaration", typet{},
                {local(variable), declareLocals(item.operands()[1], declared)}});
        }
        auto body = declareLocals(e.operands()[property ? 1 : 0], declared);
        const auto type = body.type();
        return exprt{"#veval_sva_locals", type, {std::move(body), std::move(declarations)}};
    }
    if (e.id() == ID_sva_sequence_match_items) {
        for (auto& item : e.operands()[1].operands()) item.id("#veval_sva_assign");
        e.id("#veval_sva_match");
    }
    for (auto& op : e.operands()) op = declareLocals(std::move(op), declared);
    return e;
}

void declareAllLocals(exprt& property) {
    std::map<irep_idt, exprt> used;
    property.visit_pre([&](const exprt& e) {
        if (e.id() == ID_sva_local) used.emplace(e.get(ID_identifier), e);
    });
    if (used.empty()) return;
    std::set<irep_idt> declared;
    property = declareLocals(std::move(property), declared);
    // A property variable without an initializer is declared around the body.
    exprt declarations{"#veval_sva_declarations"};
    for (const auto& [name, variable] : used)
        if (!declared.count(name)) {
            std::set<irep_idt> none;
            declarations.add_to_operands(exprt{"#veval_sva_declaration", typet{},
                {declareLocals(variable, none), nil_exprt{}}});
        }
    if (declarations.operands().empty()) return;
    auto* body = &property;
    while (body->id() == ID_sva_assume || body->id() == ID_sva_always) body = &body->operands()[0];
    const auto type = body->type();
    *body = exprt{"#veval_sva_locals", type, {*body, std::move(declarations)}};
}

// The values that an integer expression can take, from its operators and types.
using Interval = std::pair<mp_integer, mp_integer>;
std::optional<Interval> interval(const exprt& e) {
    if (const auto value = numeric_cast<mp_integer>(e)) return Interval{*value, *value};
    if (e.type().id() != ID_unsignedbv && e.type().id() != ID_signedbv) return {};
    const auto& type = to_integer_bitvector_type(e.type());
    const Interval all{type.smallest(), type.largest()};
    std::optional<Interval> result;
    if (e.id() == ID_typecast) {
        result = interval(to_typecast_expr(e).op());
    } else if ((e.id() == ID_plus || e.id() == ID_minus) && e.operands().size() == 2) {
        const auto a = interval(e.operands()[0]), b = interval(e.operands()[1]);
        if (a && b)
            result = e.id() == ID_plus ? Interval{a->first + b->first, a->second + b->second}
                                       : Interval{a->first - b->second, a->second - b->first};
    } else if (e.id() == ID_concatenation && e.operands().size() == 2 && e.type().id() == ID_unsignedbv &&
               numeric_cast<mp_integer>(e.operands()[0]) == mp_integer{0}) {
        result = e.operands()[1].type().id() == ID_bool ? Interval{0, 1} : interval(e.operands()[1]);
        if (result && result->first < 0) result.reset();
    }
    return result && result->first >= all.first && result->second <= all.second ? result : all;
}

bool alwaysHolds(const exprt& e) {
    if (e.id() == ID_and) return std::all_of(e.operands().begin(), e.operands().end(), alwaysHolds);
    if (e.id() != ID_ge && e.id() != ID_le && e.id() != ID_gt && e.id() != ID_lt) return e == true;
    const auto a = interval(e.operands()[0]), b = interval(e.operands()[1]);
    if (!a || !b) return false;
    return e.id() == ID_ge ? a->first >= b->second : e.id() == ID_gt ? a->first > b->second
         : e.id() == ID_le ? a->second <= b->first : a->second < b->first;
}

// Slang gives an operation that can read X a free value for that case:
// started ? $past(x) : free, or divisor != 0 ? n / divisor : free. The reader of
// the product adds the case again, so keep the operation alone. Two reads have
// two free values: keep the name of the value, so that they stay different.
void restoreOperation(exprt& operation, const exprt& free) {
    operation.set("veval_free_value", free.get(ID_identifier));
}

// Turn `value` into $past calls if `cold` is `value` with a free value for each.
bool restorePast(exprt& value, const exprt& cold, const exprt& ticks) {
    if (cold.id() == ID_nondet_symbol) {
        if (value.id() != ID_verilog_past || to_verilog_past_expr(value).ticks() != ticks) return false;
        restoreOperation(value, cold);
        return true;
    }
    if (value == cold) return true;
    if (value.id() != cold.id() || value.type() != cold.type() || value.operands().empty() ||
        value.operands().size() != cold.operands().size()) return false;
    for (std::size_t i = 0; i < value.operands().size(); ++i)
        if (!restorePast(value.operands()[i], cold.operands()[i], ticks)) return false;
    return true;
}

// Decode a known four-state aval/bval constant (bval == 0) of width W bits.
std::optional<std::pair<std::size_t, mp_integer>> knownFourStateConstant(const exprt& expr) {
    const auto& e = skip_typecast(expr);
    if (!can_cast_type<bitvector_typet>(e.type())) return {};
    const auto total = to_bitvector_type(e.type()).get_width();
    if (total < 2 || (total & 1) != 0) return {};
    const auto width = total / 2;
    if (e.is_constant()) {
        const auto bits = bvrep2integer(to_constant_expr(e).get_value(), total, false);
        if (bits >= power(2, width)) return {};
        return std::make_pair(width, bits);
    }
    if (e.id() == ID_concatenation && e.operands().size() == 2) {
        const auto& bval = skip_typecast(e.operands()[0]);
        const auto& aval = skip_typecast(e.operands()[1]);
        if (!bval.is_constant() || !aval.is_constant()) return {};
        const auto bvalInt = bval.type().id() == ID_bool
            ? (bval.is_true() ? mp_integer{1} : mp_integer{0})
            : can_cast_type<bitvector_typet>(bval.type())
                ? bvrep2integer(to_constant_expr(bval).get_value(), to_bitvector_type(bval.type()).get_width(), false)
                : mp_integer{1};
        if (bvalInt != 0) return {};
        if (aval.type().id() == ID_bool)
            return std::make_pair(width, aval.is_true() ? mp_integer{1} : mp_integer{0});
        if (!can_cast_type<bitvector_typet>(aval.type())) return {};
        return std::make_pair(
            width,
            bvrep2integer(to_constant_expr(aval).get_value(), to_bitvector_type(aval.type()).get_width(), false));
    }
    return {};
}

// In an assertion's `disable iff (C) body', replacing four-state `a !== c'
// (with c free of X/Z) by two-valued `a != c' in a positive position of C only
// weakens the disable trigger (an X in a makes `!==` true, disabling more often),
// so proving the local property with `!=` soundly proves the original assertion.
void strengthenDisableCondition(exprt& e) {
    if (e.id() == ID_and || e.id() == ID_or || e.id() == ID_typecast || e.id() == ID_sva_boolean) {
        for (auto& op : e.operands()) strengthenDisableCondition(op);
        return;
    }
    if (e.id() != ID_notequal || e.operands().size() != 2) return;
    // Truth conversion wraps a 1-bit result as `(x != 0)`.
    if (e.operands()[1] == 0 && e.operands()[0].type().id() != ID_bv) {
        strengthenDisableCondition(e.operands()[0]);
        return;
    }
    for (int side = 0; side < 2; ++side) {
        const auto& candidate = skip_typecast(e.operands()[side]);
        const auto& literal = e.operands()[1 - side];
        const auto& lost = candidate.find("#lost_value");
        if (lost.is_nil()) continue;
        const auto known = knownFourStateConstant(literal);
        if (!known) continue;
        exprt twoValued = verilog_lowering(static_cast<const exprt&>(lost));
        if (has_subexpr(twoValued, ID_nondet_symbol)) continue;
        const auto [width, value] = *known;
        if (twoValued.type().id() == ID_bool && width == 1) {
            e = notequal_exprt{std::move(twoValued), from_integer(value, bool_typet{})};
            return;
        }
        if (can_cast_type<bitvector_typet>(twoValued.type())) {
            const unsignedbv_typet target{width};
            e = notequal_exprt{
                typecast_exprt::conditional_cast(std::move(twoValued), target),
                from_integer(value, target)};
            return;
        }
    }
}

void strengthenDisableInequality(exprt& property) {
    exprt* head = &property;
    while (head->id() == ID_sva_always) head = &head->operands()[0];
    if (head->id() == ID_sva_disable_iff)
        strengthenDisableCondition(to_sva_disable_iff_expr(*head).condition());
}

// EBMC reads an out-of-range element as a free value too. Drop that branch
// where the index cannot leave the range, as in words[4 + index] over [7:4].
void dropFreeBranches(exprt& e) {
    if (e.id() == ID_if && has_subexpr(to_if_expr(e).false_case(), ID_nondet_symbol)) {
        const auto& condition = to_if_expr(e).cond();
        const auto& free = to_if_expr(e).false_case();
        exprt value = to_if_expr(e).true_case();
        const bool isDivision = value.id() == ID_div || value.id() == ID_mod;
        if (isDivision && free.id() == ID_nondet_symbol && condition.id() == ID_notequal &&
            to_notequal_expr(condition).lhs() == to_binary_expr(value).op1() &&
            to_notequal_expr(condition).rhs() == 0) {
            restoreOperation(value, free);
            e = std::move(value);
        } else if (alwaysHolds(condition) ||
                   (condition.id() == ID_verilog_past && to_verilog_past_expr(condition).what() == true &&
                    restorePast(value, free, to_verilog_past_expr(condition).ticks()))) {
            e = std::move(value);
        }
    }
    for (auto& op : e.operands()) dropFreeBranches(op);
}

// EBMC gives a large value, such as the result of an inlined function, an
// auxiliary wire of the module. Replace each by nested let bindings, which
// keep the sharing and which a product prints as an automatic function.
class AuxiliaryValues {
public:
    explicit AuxiliaryValues(const transition_systemt& system) { define(system.trans_expr.invar(), system.symbol_table); }

    void expand(exprt& e) const {
        if (e.id() == ID_symbol) {
            if (values.count(to_symbol_expr(e).identifier())) e = closed(std::move(e));
            return;
        }
        bool found = false;
        for (const auto& op : static_cast<const exprt&>(e).operands()) found |= contains(op);
        if (found && isLarger(e, 200) && !has_temporal_operator(e)) e = closed(std::move(e));
        else if (found) for (auto& op : e.operands()) expand(op);
    }

private:
    using Bindings = std::vector<std::pair<symbol_exprt, exprt>>;
    std::map<irep_idt, exprt> values;

    // Only a conjunct of the invariant is a definition. An equality inside a
    // value is a comparison.
    void define(const exprt& invariant, const symbol_tablet& symbols) {
        if (invariant.id() == ID_and) {
            for (const auto& op : invariant.operands()) define(op, symbols);
        } else if (invariant.id() == ID_equal && to_equal_expr(invariant).lhs().id() == ID_symbol) {
            const auto id = to_symbol_expr(to_equal_expr(invariant).lhs()).identifier();
            const auto* symbol = symbols.lookup(id);
            if (symbol && symbol->is_auxiliary && !symbol->is_state_var) values.emplace(id, to_equal_expr(invariant).rhs());
        }
    }
    static symbol_exprt marked(symbol_exprt symbol) {
        symbol.set("#veval_sva_function_local", true);
        return symbol;
    }
    bool contains(const exprt& e) const {
        if (values.empty()) return false;
        if (e.id() == ID_symbol) return values.count(to_symbol_expr(e).identifier());
        for (const auto& op : e.operands()) if (contains(op)) return true;
        return false;
    }
    // Whether the expression has more than `limit` parts.
    static bool isLarger(const exprt& e, std::size_t limit) {
        std::size_t size = 0;
        std::vector<const exprt*> pending{&e};
        while (!pending.empty() && size <= limit) {
            const auto& operands = pending.back()->operands();
            pending.pop_back();
            ++size;
            for (const auto& op : operands) pending.push_back(&op);
        }
        return size > limit;
    }
    // Name each computed value whose bits are read, as SystemVerilog requires,
    // and each one that is used twice. EBMC shares such a value; written out
    // at each use, nested uses would make the text grow exponentially.
    struct Part {
        bool isNamed = false;
        std::optional<symbol_exprt> name;
    };
    using Parts = std::unordered_map<exprt, Part, irep_hash>;
    static void findParts(const exprt& e, Parts& parts) {
        if (e.id() == ID_verilog_past || e.operands().empty()) return;
        const auto [part, isFirst] = parts.try_emplace(e);
        if (!isFirst) {
            part->second.isNamed |= (e.type().id() == ID_bool || can_cast_type<bitvector_typet>(e.type())) && isLarger(e, 8);
            return;
        }
        for (const auto& op : e.operands()) findParts(op, parts);
        if (e.id() != ID_extractbit && e.id() != ID_extractbits) return;
        const auto& read = e.operands()[0];
        if (!read.operands().empty() && read.id() != ID_index && read.id() != ID_member) parts[read].isNamed = true;
    }
    static void nameParts(exprt& e, Parts& parts, Bindings& bindings) {
        const auto part = parts.find(e);
        const bool isNamed = part != parts.end() && part->second.isNamed;
        if (!isNamed || !part->second.name) {
            if (e.id() != ID_verilog_past) for (auto& op : e.operands()) nameParts(op, parts, bindings);
            if (!isNamed) return;
            part->second.name = marked(symbol_exprt{"veval::part" + std::to_string(bindings.size()), e.type()});
            bindings.emplace_back(*part->second.name, std::move(e));
        }
        e = *part->second.name;
    }
    // `value` with the names it needs. The argument of $past is a scope of its
    // own: it is evaluated in another cycle than the names around it.
    exprt closed(exprt value) const {
        Bindings bindings;
        std::set<irep_idt> seen;
        Parts parts;
        bind(value, seen, parts, bindings);
        for (auto it = bindings.rbegin(); it != bindings.rend(); ++it)
            value = let_exprt{it->first, it->second, value};
        if (!bindings.empty()) value.set("#veval_sva_compact_function", true);
        return value;
    }
    void bind(exprt& value, std::set<irep_idt>& seen, Parts& parts, Bindings& bindings) const {
        bindAuxiliaries(value, seen, parts, bindings);
        findParts(value, parts);
        nameParts(value, parts, bindings);
    }
    // Definitions before their uses.
    void bindAuxiliaries(exprt& e, std::set<irep_idt>& seen, Parts& parts, Bindings& bindings) const {
        if (e.id() == ID_verilog_past) {
            auto& what = to_verilog_past_expr(e).what();
            what = closed(what);
        } else if (e.id() == ID_symbol) {
            if (!values.count(to_symbol_expr(e).identifier())) return;
            bindAuxiliary(to_symbol_expr(e), seen, parts, bindings);
            e = marked(to_symbol_expr(e));
        } else {
            for (auto& op : e.operands()) bindAuxiliaries(op, seen, parts, bindings);
        }
    }
    void bindAuxiliary(const symbol_exprt& symbol, std::set<irep_idt>& seen,
                       Parts& parts, Bindings& bindings) const {
        if (!seen.insert(symbol.identifier()).second) return;
        auto value = values.at(symbol.identifier());
        if (has_subexpr(value, ID_nondet_symbol)) dropFreeBranches(value);
        bind(value, seen, parts, bindings);
        bindings.emplace_back(marked(symbol), std::move(value));
    }
};

// EBMC passes an array to a function element by element: restore the array.
// An element of a conditional array is a conditional element, because only a
// named array can be indexed.
void readNamedArrays(exprt& e) {
    if (e.id() == ID_index && to_index_expr(e).array().id() == ID_if) {
        const auto read = to_index_expr(e);
        const auto& choice = to_if_expr(read.array());
        e = if_exprt{choice.cond(), index_exprt{choice.true_case(), read.index(), read.type()},
                     index_exprt{choice.false_case(), read.index(), read.type()}};
    }
    for (auto& op : e.operands()) readNamedArrays(op);
    if (const auto* source = frontend::copiedAggregate(e)) {
        exprt whole = *source;
        e = std::move(whole);
    }
}

} // namespace

void readSourceProperties(const symbol_tablet& source, transition_systemt& system) {
    std::map<irep_idt, const exprt*> written;
    for (const auto& [name, module] : source.symbols)
        if (module.type.id() == ID_module)
            module.value.visit_pre([&](const exprt& e) {
                const auto id = e.get(ID_identifier);
                const auto* symbol = id.empty() ? nullptr : source.lookup(id);
                if (symbol && symbol->is_property && !e.operands().empty()) written.emplace(id, &e);
            });
    const AuxiliaryValues auxiliary{system};
    for (auto it = system.symbol_table.begin(); it != system.symbol_table.end(); ++it) {
        if (!it->second.is_property || it->second.value.is_nil()) continue;
        auto& value = it.get_writeable_symbol().value;
        if (has_subexpr(value, ID_nondet_symbol)) {
            if (value.id() != ID_sva_assume && !has_subexpr(value, ID_sva_assume))
                strengthenDisableInequality(value);
            dropFreeBranches(value);
        }
        auxiliary.expand(value);
        readNamedArrays(value);
        declareAllLocals(value);
        const auto statement = written.find(it->first);
        if (statement == written.end()) continue;
        SourceScan scan{source, {}, false, {}};
        scan.visit(*statement->second);
        if (!scan.xzOperator.empty()) value.set(sourceXzOperator, scan.xzOperator);
        if (scan.samplingArguments) value.set(sourceSamplingArguments, true);
    }
}

} // namespace veval::sva
