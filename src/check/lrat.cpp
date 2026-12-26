#include "lrat.hpp"

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iterator>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace crisp::check {
namespace {
// A number in binary LRAT: twice its absolute value, plus 1 if it is negative, in groups of 7 bits.
void put(std::string& text, std::size_t code) {
    for (; code >= 128; code >>= 7) text += char(128 | (code & 127));
    text += char(code);
}

void save(const std::string& text, const std::filesystem::path& path) {
    std::ofstream out(path, std::ios::binary);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out << text;
}

// Literals are 2 * variable, plus 1 for the negation.
using Lit = std::uint32_t;
constexpr Lit none = std::numeric_limits<Lit>::max();

// The clauses of a DIMACS file, numbered from 0.
struct Formula {
    std::vector<Lit> lits;
    std::vector<std::size_t> starts{0};
    std::size_t variables = 0;

    explicit Formula(const std::filesystem::path& path) {
        std::ifstream in(path, std::ios::binary);
        std::string p, cnf;
        std::size_t clauses = 0;
        const auto require = [&](bool valid) {
            if (!valid) throw std::runtime_error("cannot read " + path.string());
        };
        // `none' and the number before it are no literals, and a clause has at least the two characters "0\n".
        require(bool(in >> p >> cnf >> variables >> clauses) && p == "p" && cnf == "cnf" && variables < none / 2 &&
                clauses < none / 2 && clauses <= std::filesystem::file_size(path) / 2);
        starts.reserve(clauses + 1);
        lits.reserve(3 * clauses);
        auto& text = *in.rdbuf();
        bool negative = false, digits = false;
        for (std::size_t number = 0; clauses;) {
            const int c = text.sbumpc();
            if (c >= '0' && c <= '9') {
                number = 10 * number + (c - '0');
                require(number <= variables);
                digits = true;
            } else if (c == '-') {
                require(!negative && !digits);
                negative = true;
            } else if (digits) {
                if (number) lits.push_back(2 * (number - 1) + negative);
                else {
                    starts.push_back(lits.size());
                    --clauses;
                }
                number = 0;
                negative = digits = false;
            } else require(!negative && (c == ' ' || c == '\n'));
        }
    }
    std::size_t size() const { return starts.size() - 1; }
    std::size_t length(std::size_t i) const { return i < size() ? starts[i + 1] - starts[i] : 0; }
    Lit at(std::size_t i, std::size_t k) const { return lits[starts[i] + k]; }
    // Clause i consists of these literals, in this order.
    template <typename... Lits> bool is(std::size_t i, Lits... wanted) const {
        std::size_t k = 0;
        return length(i) == sizeof...(wanted) && ((at(i, k++) == wanted) && ...);
    }
};

// A clause that a step of the proof uses: one of the formula, or the implication from a literal to its representative.
struct Hint {
    bool implication;
    Lit index;
};
struct Step {
    std::vector<Lit> clause;
    std::vector<Hint> hints;
};

class Prover {
public:
    explicit Prover(const std::filesystem::path& path)
        : f_(path), definition_(f_.variables, none), represent_(f_.variables, none) {}

    bool prove(const std::filesystem::path& proof) {
        if (!read_definitions()) return false;
        for (Lit v = 0; v < f_.variables; ++v)
            if (!merge(v)) return false;
        const auto facts = propagate();
        const auto end = finish(facts);
        if (!end) return false;
        write(*end, proof);
        if (!facts.empty()) trim(proof); // most of them are not needed
        return true;
    }

private:
    const Formula f_;
    // The first clause that defines a variable: a unit clause, two clauses for x = y or three for a gate.
    std::vector<Lit> definition_;
    std::vector<Lit> represent_; // the literal that stands for all variables equal to this one
    std::vector<Lit> order_;     // the variables that others represent, each after those it depends on
    std::vector<Lit> units_;
    std::optional<Lit> goal_;
    std::unordered_map<Lit, Lit> differ_;            // d: the two clauses that make x and y differ if d holds
    std::unordered_map<std::uint64_t, Lit> gates_;   // by their inputs
    struct Known {
        Lit clause, lit; // the clause consists of this literal
    };
    std::unordered_map<Lit, Known> known_;           // representatives that hold
    std::optional<Lit> constant_;                    // the first unit clause that defines a variable

    Lit of(Lit lit) const { return represent_[lit >> 1] ^ (lit & 1); }
    bool gate(Lit i) const { return f_.length(i) == 2 && f_.at(i, 0) == f_.at(i + 1, 0); }

    bool read_definitions() {
        for (std::size_t i = 0; i < f_.size();) {
            const auto length = f_.length(i);
            if (length == 1) {
                units_.push_back(i++);
                continue;
            }
            if (length == 2 && f_.length(i + 1) == 2) {
                const Lit x = f_.at(i, 0) ^ 1, y = f_.at(i, 1);
                const bool equal = f_.is(i + 1, x, y ^ 1);
                if (equal || (f_.at(i + 1, 0) == (x ^ 1) && !(x & 1) && f_.is(i + 2, x, y ^ 1, f_.at(i + 1, 1) ^ 1))) {
                    if (definition_[x >> 1] != none) return false;
                    definition_[x >> 1] = i;
                    i += equal ? 2 : 3;
                    continue;
                }
            }
            if (length == 3 && f_.is(i + 1, f_.at(i, 0), f_.at(i, 1) ^ 1, f_.at(i, 2) ^ 1)) {
                differ_[f_.at(i, 0) ^ 1] = i;
                i += 2;
                continue;
            }
            if (goal_) return false;
            goal_ = i++;
        }
        for (const auto i : units_)
            if (auto& definition = definition_[f_.at(i, 0) >> 1]; definition == none) definition = i;
        return true;
    }

    // Find the representative of a variable, after those of the variables in its definition.
    bool merge(Lit root) {
        constexpr Lit open = none - 1;
        for (std::vector<Lit> stack{root}; !stack.empty();) {
            const auto v = stack.back();
            if (represent_[v] < open) {
                stack.pop_back();
                continue;
            }
            const bool again = represent_[v] == open;
            const auto i = definition_[v];
            Lit result = 2 * v;
            if (i == none) {
            } else if (f_.length(i) == 1) {
                if (constant_) result = f_.at(*constant_, 0) ^ (f_.at(i, 0) & 1);
                else constant_ = i;
            } else {
                const Lit x = f_.at(i, 1), y = gate(i) ? f_.at(i + 1, 1) : x;
                if (!again) {
                    represent_[v] = open;
                    for (const auto lit : {x, y}) {
                        if (represent_[lit >> 1] == open) return false; // a cycle
                        if (represent_[lit >> 1] == none) stack.push_back(lit >> 1);
                    }
                    if (stack.back() != v) continue;
                }
                if (gate(i)) {
                    const auto [low, high] = std::minmax({of(x), of(y)});
                    result = 2 * gates_.try_emplace(std::uint64_t(high) << 32 | low, v).first->second;
                } else result = of(x) ^ !(f_.at(i, 0) & 1);
            }
            represent_[v] = result;
            if (result != 2 * v) order_.push_back(v);
            stack.pop_back();
        }
        return true;
    }

    // Find the literals that hold: those of the unit clauses, and the inputs of a gate that holds. Returns the proofs of
    // the latter.
    std::vector<Step> propagate() {
        std::vector<Step> steps;
        std::vector<Lit> open;
        const auto learn = [&](Lit clause, Lit lit) {
            const bool added = known_.try_emplace(of(lit), Known{clause, lit}).second;
            if (added) open.push_back(of(lit));
            return added;
        };
        for (const auto i : units_) learn(i, f_.at(i, 0));
        while (!open.empty()) {
            const auto lit = open.back(), i = definition_[lit >> 1];
            open.pop_back();
            if (lit & 1 || i == none || !gate(i)) continue;
            const auto fact = known_.at(lit);
            for (const Lit k : {0, 1}) {
                const auto input = f_.at(i + k, 1);
                if (!learn(f_.size() + steps.size(), input)) continue;
                Step step{{input}, {{false, fact.clause}}};
                to(step.hints, fact.lit);
                step.hints.push_back({false, i + k});
                steps.push_back(std::move(step));
            }
        }
        return steps;
    }

    // Uses of the implication from a literal to its representative, and of the converse.
    void to(std::vector<Hint>& hints, Lit lit) const {
        if (of(lit) != lit) hints.push_back({true, lit});
    }
    void from(std::vector<Hint>& hints, Lit lit) const { to(hints, lit ^ 1); }

    // Why a literal implies its representative.
    Step implication(Lit lit) const {
        const auto v = lit >> 1, i = definition_[v];
        Step step{{lit ^ 1, of(lit)}, {}};
        auto& hints = step.hints;
        if (f_.length(i) == 1) hints.push_back({false, f_.at(i, 0) == lit ? *constant_ : i});
        else if (gate(i)) {
            // If all inputs of one gate hold, so do those of the other.
            const auto u = definition_[represent_[v] >> 1];
            const auto [a, b] = lit & 1 ? std::pair{u, i} : std::pair{i, u};
            for (const Lit k : {0, 1}) hints.push_back({false, a + k});
            for (const Lit k : {0, 1}) to(hints, f_.at(a + k, 1));
            for (const Lit k : {0, 1}) from(hints, f_.at(b + k, 1));
            hints.push_back({false, b + 2});
        } else {
            const auto side = f_.at(i, 0) == lit ? 1 : 0; // of x = y: the clause that contains the negation of `lit'
            hints.push_back({false, i + side});
            to(hints, f_.at(i + side, 1));
        }
        return step;
    }

    // The last steps, after these ones: every literal of the goal is false, or two known literals contradict each other.
    std::optional<std::vector<Step>> finish(std::vector<Step> steps) const {
        Step last;
        if (!goal_) {
            for (const auto& [lit, fact] : known_)
                if (const auto other = known_.find(lit ^ 1); other != known_.end()) {
                    for (const auto& known : {fact, other->second}) {
                        last.hints.push_back({false, known.clause});
                        to(last.hints, known.lit);
                    }
                    steps.push_back(std::move(last));
                    return steps;
                }
            return std::nullopt;
        }
        for (std::size_t k = 0; k < f_.length(*goal_); ++k) {
            const auto lit = f_.at(*goal_, k);
            if (const auto fact = known_.find(of(lit ^ 1)); fact != known_.end()) {
                last.hints.push_back({false, fact->second.clause});
                to(last.hints, fact->second.lit);
                from(last.hints, lit ^ 1);
                continue;
            }
            const auto pair = differ_.find(lit);
            if (pair == differ_.end()) return std::nullopt;
            const auto i = pair->second, x = f_.at(i, 1), y = f_.at(i, 2);
            if (of(x) != of(y)) return std::nullopt;
            // x and y are equal, so the first clause makes both true and the second both false.
            Step equal{{lit ^ 1, of(x)}, {}}, never{{lit ^ 1}, {{false, Lit(f_.size() + steps.size())}}};
            for (const auto side : {x, y}) to(equal.hints, side);
            equal.hints.push_back({false, i});
            for (const auto side : {x, y}) from(never.hints, side);
            never.hints.push_back({false, i + 1});
            steps.push_back(std::move(equal));
            steps.push_back(std::move(never));
            last.hints.push_back({false, Lit(f_.size() + steps.size() - 1)});
        }
        last.hints.push_back({false, *goal_});
        steps.push_back(std::move(last));
        return steps;
    }

    // Write the implications that the last steps need, directly or not, and then the last steps. Their numbers follow
    // those of the formula; here, those of the last steps leave the implications out.
    void write(const std::vector<Step>& last, const std::filesystem::path& path) const {
        std::vector<Lit> number(2 * f_.variables); // of the implication from each literal
        const auto need = [&](const Step& step) {
            for (const auto& hint : step.hints) if (hint.implication) number[hint.index] = 1;
        };
        for (const auto& step : last) need(step);
        for (auto v = order_.rbegin(); v != order_.rend(); ++v)
            for (const Lit lit : {2 * *v, 2 * *v + 1}) if (number[lit]) need(implication(lit));
        std::string text;
        std::size_t next = f_.size(), first = 0;
        const auto add = [&](const Step& step) {
            text += 'a';
            put(text, 2 * ++next);
            for (const auto lit : step.clause) put(text, lit + 2);
            put(text, 0);
            for (const auto& hint : step.hints)
                put(text, 2 * std::size_t(hint.implication ? number[hint.index]
                                                           : hint.index + 1 + (hint.index < f_.size() ? 0 : first)));
            put(text, 0);
        };
        for (const auto v : order_)
            for (const Lit lit : {2 * v, 2 * v + 1}) if (number[lit]) {
                add(implication(lit));
                number[lit] = next;
            }
        first = next - f_.size();
        for (const auto& step : last) add(step);
        save(text, path);
    }
};

} // namespace

bool prove_by_structure(const std::filesystem::path& formula, const std::filesystem::path& proof) {
    return Prover(formula).prove(proof);
}

void trim(const std::filesystem::path& proof) {
    std::string text;
    {
        std::ifstream in(proof, std::ios::binary);
        text.assign(std::istreambuf_iterator<char>(in), {});
    }
    std::size_t at = 0;
    bool readable = true;
    const auto number = [&] {
        std::size_t code = 0;
        for (int shift = 0; shift < 63; shift += 7) {
            if (at == text.size()) break;
            const unsigned char byte = text[at++];
            code |= std::size_t(byte & 127) << shift;
            if (byte < 128) return code;
        }
        readable = false;
        return std::size_t(0);
    };
    struct Added {
        std::size_t id, clause, hints; // clause, hints: where they start in the text
    };
    std::vector<Added> added;
    for (bool refuted = false; !refuted;) {
        if (at == text.size()) return;
        const char kind = text[at++];
        if (kind == 'd') {
            while (number());
        } else if (kind == 'a') {
            const auto id = number() / 2, clause = at;
            while (number());
            refuted = at == clause + 1;
            if (!added.empty() && id <= added.back().id) return;
            added.push_back({id, clause, at});
            while (const auto hint = number()) if (hint & 1) return; // not implied by unit propagation
        } else return;
        if (!readable) return;
    }
    // The new number of each clause that is needed.
    const auto first = added.front().id;
    std::vector<std::size_t> numbers(added.back().id - first + 1);
    numbers.back() = 1;
    for (auto step = added.rbegin(); step != added.rend(); ++step) {
        if (!numbers[step->id - first]) continue;
        at = step->hints;
        while (const auto hint = number() / 2) {
            if (hint >= step->id) return;
            if (hint >= first) numbers[hint - first] = 1;
        }
    }
    std::string shorter;
    auto next = first;
    for (const auto& step : added) {
        auto& id = numbers[step.id - first];
        if (!id) continue;
        id = next++;
        shorter += 'a';
        put(shorter, 2 * id);
        shorter.append(text, step.clause, step.hints - step.clause);
        at = step.hints;
        while (const auto hint = number() / 2) put(shorter, 2 * (hint < first ? hint : numbers[hint - first]));
        put(shorter, 0);
    }
    save(shorter, proof);
}

} // namespace crisp::check
