#pragma once
// What a search about an AIGER circuit finds. Nothing here is trusted: vmc-check verifies a certificate of each answer.

#include <functional>
#include <memory>
#include <string>
#include <variant>
#include <vector>

struct aiger;

namespace crisp::ic3 {

// Asked often, from the thread that searches: whether to give up.
using Stop = std::function<bool()>;

// No bad state is reachable. The certificate is one of two circuits:
// - an inductive invariant that excludes the bad states: no latches, input k is latch k of the model, all outputs hold;
// - a copy of the model with a stronger property that is 1-inductive: its bad state is one of the model or a violation of
//   the invariant. It is needed if the invariant relies on the property or on the constraints of the first cycle.
struct Safe {
    std::shared_ptr<aiger> certificate;
};

// A run from reset to a bad state in its last cycle. The constraints hold in all of its cycles.
struct Unsafe {
    std::vector<bool> state;               // the latches in the first cycle
    std::vector<std::vector<bool>> inputs; // by cycle
};

struct Unknown {
    std::string reason;
};

using Answer = std::variant<Unknown, Safe, Unsafe>;

} // namespace crisp::ic3
