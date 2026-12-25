#include "gates.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>

namespace crisp::ic3 {

Lit Gates::add(Lit a, Lit b) {
    if (inputs_.size() > std::numeric_limits<int>::max() / 4) throw std::length_error("the circuit is too large");
    inputs_.emplace_back(a, b);
    return 2 * (size() - 1);
}

Lit Gates::land(Lit a, Lit b) {
    if (a > b) std::swap(a, b);
    if (a == no || a == (b ^ 1)) return no;
    if (a == yes || a == b) return b;
    const auto [found, added] = known_.try_emplace(std::uint64_t(a) << 32 | b, no);
    if (added) found->second = add(a, b);
    return found->second;
}

Lit Gates::land(const Lits& lits) {
    Lit result = yes;
    for (const auto lit : lits) result = land(result, lit);
    return result;
}

const std::vector<unsigned>& Gates::cone(const Lits& roots) const {
    seen_.resize(size());
    if (++calls_ == 0) {
        std::fill(seen_.begin(), seen_.end(), 0);
        calls_ = 1;
    }
    cone_.clear();
    const auto visit = [this](Lit lit) {
        const auto variable = lit >> 1;
        if (variable == 0 || seen_[variable] == calls_) return;
        seen_[variable] = calls_;
        cone_.push_back(variable);
    };
    for (const auto root : roots) visit(root);
    for (std::size_t i = 0; i < cone_.size(); ++i)
        if (is_gate(cone_[i])) {
            const auto [a, b] = inputs_[cone_[i]];
            visit(a);
            visit(b);
        }
    return cone_;
}

} // namespace crisp::ic3
