#include "LocalVariables.h"

#include <temporal-logic/temporal_logic.h>
#include <util/expr_util.h>
#include <util/std_expr.h>
#include <verilog/sva_expr.h>

#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <stdexcept>
#include <string>

namespace veval::sva {
namespace {
constexpr const char *localsId = "#veval_sva_locals";
[[noreturn]] void refuse(const std::string &why) { throw std::runtime_error("SVA-LOCALS: " + why); }

exprt withoutLocalDeclarations(exprt e) {
    if (e.id() == localsId)
        e = exprt{e.operands().at(0)};
    for (auto &op : e.operands())
        op = withoutLocalDeclarations(std::move(op));
    return e;
}

// Give the variables names of their own; the display names stay distinct.
exprt renameLocalVariables(exprt e) {
    std::map<irep_idt, symbol_exprt> renames;
    std::set<std::string> displayNames;
    for (const auto &d : localDeclarations(e)) {
        const auto &old = to_symbol_expr(d.operands()[0]);
        const auto name = "__cf_local_" + std::to_string(renames.size());
        auto display = id2string(old.get("#veval_sva_local_name"));
        if (display.empty())
            display = name;
        while (!displayNames.insert(display).second)
            display += "_";
        symbol_exprt value{name, old.type()};
        value.set("#veval_sva_local", true);
        value.set("#veval_sva_local_name", display);
        if (!renames.emplace(old.identifier(), value).second)
            refuse("duplicate local declaration");
    }
    e.visit_pre([&](exprt &n) {
        if (n.id() != ID_symbol)
            return;
        const auto f = renames.find(to_symbol_expr(n).identifier());
        if (f != renames.end())
            n = f->second;
    });
    return e;
}

// An initializer belongs to the attempt of its own declaration. Hoisting one
// from a delayed sequence would sample it too early.
void refuseNestedInitializers(const exprt &e, bool outer) {
    if (e.id() == localsId) {
        for (const auto &d : e.operands()[1].operands())
            if (!outer && d.operands()[1].is_not_nil())
                refuse("initializer in a nested sequence/property is not supported");
        return refuseNestedInitializers(e.operands()[0], outer);
    }
    const bool shell = e.id() == ID_sva_always || e.id() == ID_sva_disable_iff ||
                       e.id() == ID_sva_sequence_property || e.id() == ID_sva_implicit_weak ||
                       e.id() == ID_sva_weak;
    for (const auto &op : e.operands())
        refuseNestedInitializers(op, outer && shell);
}
} // namespace

bool hasLocalVariables(const exprt &e) { return has_subexpr(e, localsId); }

std::vector<exprt> localDeclarations(const exprt &e) {
    std::vector<exprt> result;
    e.visit_pre([&](const exprt &n) {
        if (n.id() == localsId)
            result.insert(result.end(), n.operands()[1].operands().begin(), n.operands()[1].operands().end());
    });
    return result;
}

exprt localVariableSentence(const exprt &raw) {
    refuseNestedInitializers(raw, true);
    const auto original = renameLocalVariables(raw);
    auto declarations = localDeclarations(original);
    for (const auto &d : declarations)
        if (const auto &type = d.operands()[0].type();
            type.id() != ID_bool && type.id() != ID_unsignedbv && type.id() != ID_signedbv)
            refuse("local variable must have a packed two-state type");

    auto body = withoutLocalDeclarations(original);
    if (body.id() == ID_sva_always)
        body = exprt{to_sva_always_expr(body).op()};
    exprt abort = nil_exprt{};
    if (body.id() == ID_sva_disable_iff) {
        const auto guarded = to_sva_disable_iff_expr(body);
        abort = guarded.condition();
        body = guarded.property();
        if (abort.type().id() != ID_bool || has_temporal_operator(abort))
            refuse("requires one outer Boolean disable iff");
    }
    if (has_subexpr(body, ID_sva_disable_iff))
        refuse("requires one outer Boolean disable iff");

    const auto type = body.type();
    exprt sentence{localsId, type, {std::move(body), exprt{"#veval_sva_declarations", typet{}, std::move(declarations)}}};
    return abort.is_nil() ? sentence : sva_disable_iff_exprt{std::move(abort), std::move(sentence)};
}
} // namespace veval::sva
