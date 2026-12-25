#pragma once
// A circuit of AND gates, simplified: constants are propagated, and equal gates are shared.

#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace crisp::ic3 {

// As in AIGER, a literal is twice its variable, plus 1 if it is negated. Variable 0 is false.
using Lit = unsigned;
using Lits = std::vector<Lit>;
constexpr Lit no = 0, yes = 1;

class Gates {
public:
    // A new input or latch.
    Lit leaf() { return add(no, no); }
    // The inputs of a gate have smaller variables than the gate.
    Lit land(Lit a, Lit b);
    Lit land(const Lits&);

    unsigned size() const { return static_cast<unsigned>(inputs_.size()); } // the number of variables
    bool is_gate(unsigned variable) const { return inputs_[variable].first != no; }
    const std::pair<Lit, Lit>& operator[](unsigned variable) const { return inputs_[variable]; }

    // The variables that the roots depend on, with those of the roots, but without variable 0. Valid until the next call.
    const std::vector<unsigned>& cone(const Lits& roots) const;

private:
    std::vector<std::pair<Lit, Lit>> inputs_{{no, no}}; // of each variable; two times `no' for a leaf
    std::unordered_map<std::uint64_t, Lit> known_;      // gates by their inputs
    mutable std::vector<unsigned> cone_, seen_;
    mutable unsigned calls_ = 0;

    Lit add(Lit a, Lit b);
};

} // namespace crisp::ic3
