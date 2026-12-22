#include "PropertySubstitution.h"

#include <util/replace_expr.h>

namespace veval {
namespace lowering {
namespace symbolic {

exprt substituteAtoms(exprt sentence, const Substitution& substitution) {
    replace_mapt replaceMap;
    for (const auto& [name, replacement] : substitution)
        replaceMap.insert({symbol_exprt{name, replacement.type()}, replacement});
    replace_expr(replaceMap, sentence);
    return sentence;
}

bool sameSentence(exprt a, exprt b, bool complements) {
    for (exprt* sentence : {&a, &b}) {
        if (complements) simplifyComplements(*sentence);
        normalizeContiguousReads(*sentence);
        dropWidthPreservingCasts(*sentence);
    }
    return a == b;
}

bool usesComplement(const Substitution& substitution) {
    for (const auto& entry : substitution) {
        const exprt* target = &entry.second;
        while (target->id() == ID_typecast)
            target = &to_typecast_expr(*target).op();
        if (target->id() == ID_bitnot || target->id() == ID_not) return true;
    }
    return false;
}

std::optional<exprt> undoHop(exprt landed, const Substitution& substitution,
                             const std::vector<ClaimedRebase>& rebased) {
    std::map<irep_idt, irep_idt> reverse;
    // child port -> the parent signal that was carried as its complement
    std::map<irep_idt, irep_idt> complemented;
    for (const auto& entry : substitution) {
        const exprt* target = &entry.second;
        while (target->id() == ID_typecast)
            target = &to_typecast_expr(*target).op();
        if (target->id() == ID_bitnot || target->id() == ID_not) {
            const exprt* inner = &to_unary_expr(*target).op();
            while (inner->id() == ID_typecast)
                inner = &to_typecast_expr(*inner).op();
            if (inner->id() != ID_symbol) return std::nullopt;
            complemented.emplace(to_symbol_expr(*inner).get_identifier(),
                                 entry.first);
            continue;
        }
        if (target->id() != ID_symbol) return std::nullopt;
        reverse.emplace(to_symbol_expr(*target).get_identifier(), entry.first);
    }
    renameAtoms(landed, reverse);
    // A port that stands for a complemented signal goes back as the
    // complement of that signal; the comparison cancels the double
    // complement. A port also renamed above is no longer a port here, so a
    // landing that used one port both ways does not round-trip.
    if (!complemented.empty()) complementAtoms(landed, complemented);

    // Indexed by port, and undone in one pass: a whole-member concatenation
    // lands several signals on the same port, and a pass per signal would
    // meet the others' selects and call a sound transport unrecovered.
    RebasesByPort byPort;
    for (const auto& one : rebased)
        byPort[one.port.get_identifier()].push_back(&one);
    if (!byPort.empty() && !unrebase(landed, byPort)) return std::nullopt;
    return landed;
}

}  // namespace symbolic
}  // namespace lowering
}  // namespace veval
