#include "PrintLanding.h"

#include "frontend/rtl/ElaboratedDesign.h"
#include "frontend/sva/LocalVariables.h"
#include "util/verilog/ExpressionPrinter.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <verilog/verilog_expr.h>

#include <functional>
#include <optional>
#include <regex>
#include <set>

namespace veval {
namespace lowering {

namespace {

std::string display(const irep_idt& id) {
    return frontend::displayName(id2string(id));
}

// Use wrapper names for direct ports and u_dut references for internal objects.
exprt bare(exprt expr, const std::string& instanceDisplay,
           const namespacet& ns) {
    if (expr.id() == ID_symbol) {
        auto name = display(to_symbol_expr(expr).get_identifier());
        if (name.compare(0, instanceDisplay.size() + 1,
                         instanceDisplay + ".") == 0)
        {
            const auto relative = name.substr(instanceDisplay.size() + 1);
            const symbolt* symbol = nullptr;
            const bool port = !ns.lookup(to_symbol_expr(expr).get_identifier(), symbol)
                && (symbol->is_input || symbol->is_output)
                && relative.find('.') == std::string::npos;
            return symbol_exprt{port ? relative : "u_dut." + relative,
                                expr.type()};
        }
        return expr;
    }
    for (auto& op : expr.operands()) op = bare(std::move(op), instanceDisplay, ns);
    // EBMC lowers $rose/$fell to a select of bit 0 (1800-2017 16.9.3). A 1-bit
    // operand is that bit, and a scalar cannot be indexed in the written spec.
    if (expr.id() == ID_extractbit && expr.operands().size() == 2 &&
        expr.operands()[1].is_zero()) {
        const auto& type = expr.operands()[0].type();
        if (type.id() == ID_bool ||
            (can_cast_type<bitvector_typet>(type) &&
             to_bitvector_type(type).get_width() == 1))
            return expr.operands()[0];
    }
    // Internal objects, and elements or members of aggregate ports, retain
    // declared ranges (only plain vector ports are declared [W-1:0]); cast
    // selects to a zero-based vector so the printed bit position reads as one.
    if ((expr.id() == ID_extractbit || expr.id() == ID_extractbits) &&
        !expr.operands().empty()) {
        exprt* source = &expr.operands()[0];
        if (source->id() == ID_lshr && !source->operands().empty())
            source = &source->operands()[0];
        const auto& type = source->type();
        const auto offset = id2string(type.get(ID_C_offset));
        const exprt* root = source;
        while ((root->id() == ID_index || root->id() == ID_member) && !root->operands().empty())
            root = &root->operands()[0];
        if (root->id() == ID_symbol &&
            (root != source ||
             id2string(to_symbol_expr(*root).get_identifier()).compare(0, 6, "u_dut.") == 0) &&
            can_cast_type<bitvector_typet>(type) &&
            ((!offset.empty() && offset != "0") || type.get_bool(ID_C_increasing))) {
            const auto width = to_bitvector_type(type).get_width();
            *source = verilog_explicit_size_cast_exprt{
                from_integer(width, integer_typet{}), *source, type};
        }
    }
    return expr;
}

bool temporal(const exprt& expr) {
    if (id2string(expr.id()).compare(0, 4, "sva_") == 0) return true;
    for (const auto& op : expr.operands())
        if (temporal(op)) return true;
    return false;
}

// Use expr2verilog except for normalized temporal connectives, aborts and locals.
bool printsDirectly(const exprt& expr) {
    if (expr.id() == "#veval_sva_locals") return false;
    if (expr.id() == ID_implies) return false;  // no case: dumps the irep
    if (expr.id() == ID_sva_disable_iff) return false;
    const auto id = id2string(expr.id());
    const bool boolean = id.compare(0, 4, "sva_") != 0 && id.compare(0, 11, "#veval_sva_") != 0;
    for (const auto& op : expr.operands())
        if ((boolean && temporal(op)) || !printsDirectly(op)) return false;  // `||' over a property
    return true;
}

std::string expressionText(const exprt& expr, const namespacet& ns) {
    return frontend::productExpression(frontend::prepareTypedPrint(expr), ns);
}

// The sentence as SystemVerilog, or nothing where it has no spelling.
std::optional<std::string> propertyText(const exprt& expr, const namespacet& ns) {
    if (expr.id() == "#veval_sva_locals") return propertyText(expr.operands()[0], ns);
    if (printsDirectly(expr)) return expressionText(expr, ns);

    auto sub = [&](const exprt& op) { return propertyText(op, ns); };

    auto join = [&](const char* keyword) -> std::optional<std::string> {
        std::string out;
        for (const auto& op : expr.operands()) {
            auto piece = sub(op);
            if (!piece) return std::nullopt;
            if (!out.empty()) out += std::string(" ") + keyword + " ";
            out += "(" + *piece + ")";
        }
        return out;
    };

    const auto& id = expr.id();

    if (id == ID_or) return join("or");
    if (id == ID_and) return join("and");
    if (id == ID_not) {
        auto piece = sub(to_unary_expr(expr).op());
        if (!piece) return std::nullopt;
        return "not (" + *piece + ")";
    }
    if (id == ID_implies) {
        auto lhs = sub(to_binary_expr(expr).lhs());
        auto rhs = sub(to_binary_expr(expr).rhs());
        if (!lhs || !rhs) return std::nullopt;
        return "(" + *lhs + ") implies (" + *rhs + ")";
    }
    if (id == ID_if && printsDirectly(expr.operands()[0])) {
        auto condition = sub(expr.operands()[0]), yes = sub(expr.operands()[1]), no = sub(expr.operands()[2]);
        if (!yes || !no) return std::nullopt;
        return "if (" + *condition + ") (" + *yes + ") else (" + *no + ")";
    }
    if (id == ID_sva_always) {
        auto piece = sub(to_unary_expr(expr).op());
        if (!piece) return std::nullopt;
        return "always (" + *piece + ")";
    }
    // The condition of an abort is a Boolean expression.
    if (id == ID_sva_disable_iff || id == ID_sva_accept_on || id == ID_sva_reject_on ||
        id == ID_sva_sync_accept_on || id == ID_sva_sync_reject_on) {
        const auto& binary = to_binary_expr(expr);
        if (!printsDirectly(binary.lhs())) return std::nullopt;
        auto condition = sub(binary.lhs()), rhs = sub(binary.rhs());
        if (!rhs) return std::nullopt;
        return (id == ID_sva_disable_iff ? "disable iff" : id2string(id).substr(4)) +
               " (" + *condition + ") (" + *rhs + ")";
    }
    if (id == ID_sva_s_eventually) {
        auto piece = sub(to_unary_expr(expr).op());
        if (!piece) return std::nullopt;
        return "s_eventually (" + *piece + ")";
    }
    if (id == ID_sva_ranged_always && expr.operands().size() == 3) {
        auto piece = sub(expr.operands()[2]);
        if (!piece) return std::nullopt;
        const auto count = [&](const exprt& bound) { // a number, or $
            const auto value = numeric_cast<mp_integer>(bound);
            return value ? integer2string(*value) : frontend::productExpression(bound, ns);
        };
        return "always [" + count(expr.operands()[0]) + ":" + count(expr.operands()[1]) + "] (" + *piece + ")";
    }
    if (id == ID_sva_overlapped_implication ||
        id == ID_sva_non_overlapped_implication) {
        const auto& binary = to_binary_expr(expr);
        if (!printsDirectly(binary.lhs())) return std::nullopt;
        auto rhs = sub(binary.rhs());
        if (!rhs) return std::nullopt;
        std::string arrow =
            id == ID_sva_overlapped_implication ? " |-> " : " |=> ";
        return expressionText(binary.lhs(), ns) + arrow + "(" + *rhs + ")";
    }

    return std::nullopt;
}

// A signal can keep its source name, such as one read under two types.
bool namesOutsideInstance(const PropertyLanding& landing) {
    const auto prefix = landing.edge->instance + ".";
    bool found = false;
    std::function<void(const exprt&)> walk = [&](const exprt& e) {
        if (e.id() == ID_symbol && !e.get_bool("#veval_sva_local") &&
            !e.get_bool("#veval_sva_function_local") &&
            display(to_symbol_expr(e).get_identifier()).compare(0, prefix.size(), prefix) != 0)
            found = true;
        for (const auto& op : e.operands()) walk(op);
    };
    walk(landing.sentence);
    return found;
}

// Render in wrapper scope and assign collision-free names to property-local variables.
exprt printedExpression(const PropertyLanding& landing, const namespacet& ns) {
    static const std::regex localIdentifier("[A-Za-z_][A-Za-z_0-9]*");
    auto expr = bare(landing.sentence, landing.edge->instance, ns);
    std::set<std::string> used{"u_dut"};
    for (const auto& port : landing.edge->ports) used.insert(port);
    std::map<irep_idt, std::string> names;
    for (const auto& d : sva::localDeclarations(expr)) {
        const auto& symbol = to_symbol_expr(d.operands()[0]);
        auto name = id2string(symbol.get("#veval_sva_local_name"));
        if (!std::regex_match(name, localIdentifier))
            name = "__cf_local_" + std::to_string(names.size());
        while (!used.insert(name).second) name += "_";
        names.emplace(symbol.identifier(), name);
    }
    expr.visit_pre([&](exprt& e) {
        if (e.id() == ID_symbol && e.get_bool("#veval_sva_local"))
            e.set("#veval_sva_local_name", names.at(to_symbol_expr(e).identifier()));
    });
    return expr;
}

std::string localDeclarationsText(const exprt& expression, const namespacet& ns) {
    std::string text;
    for (const auto& d : sva::localDeclarations(expression)) {
        const auto& symbol = to_symbol_expr(d.operands()[0]);
        const auto& type = symbol.type();
        const unsigned width = type.id() == ID_bool ? 1 : to_bitvector_type(type).get_width();
        const auto name = id2string(symbol.get("#veval_sva_local_name"));
        text += "bit " + std::string(type.id() == ID_signedbv ? "signed " : "") +
            "[" + std::to_string(width - 1) + ":0] " + name;
        if (d.operands()[1].is_not_nil())
            text += " = " + frontend::productExpression(frontend::prepareTypedPrint(
                frontend::prepareFunctionPrint(d.operands()[1], ns).expression), ns);
        text += "; ";
    }
    if (!text.empty()) text.pop_back();
    return text;
}

}  // namespace

void printLanding(PropertyLanding& landing, const namespacet& ns) {
    if (!landing.edge->outsideDriven.empty()) {
        landing.refusal = "the design drives " + landing.edge->outsideDriven + " from outside the instance";
        return;
    }
    if (!landing.edge->productPortError.empty()) {
        landing.refusal = landing.edge->productPortError;
        return;
    }
    if (namesOutsideInstance(landing)) {
        landing.refusal = "the property reads a signal outside the instance";
        return;
    }
    try {
        const auto expression = printedExpression(landing, ns);
        auto print = frontend::prepareFunctionPrint(expression, ns);
        const auto text = propertyText(print.expression, ns);
        // EBMC's printer dumps the tree of an operator that it does not know.
        if (!text || text->find('\n') != std::string::npos) {
            landing.refusal = "the property has no SystemVerilog spelling";
            return;
        }
        landing.text = *text;
        landing.functions = std::move(print.definitions);
        landing.declarations = localDeclarationsText(expression, ns);
    } catch (const frontend::FunctionPrintError& error) {
        landing.refusal = error.what();
    }
}

}  // namespace lowering
}  // namespace veval
