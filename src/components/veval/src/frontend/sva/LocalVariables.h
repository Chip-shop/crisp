#pragma once

#include <util/expr.h>

#include <vector>

namespace veval::sva {
bool hasLocalVariables(const exprt &);
// Local declarations, in lexical order.
std::vector<exprt> localDeclarations(const exprt &);
// The sentence of an assertion with local variables: its declarations hoisted
// around the body, inside the abort. Unsupported shapes throw with a reason.
exprt localVariableSentence(const exprt &original);
} // namespace veval::sva
