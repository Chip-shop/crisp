#ifndef EBMC_SLANG_SVA_COST_H
#define EBMC_SLANG_SVA_COST_H

#include <algorithm>
#include <cstddef>

namespace slang_to_ebmc
{
// The budget for what EBMC's rewriters expand in one property. The four
// analyses that enforce it (check_sequence on lowered sequences,
// sequence_hazard on written ones, temporal_hazard on bound properties and
// temporal_retryt::unsafe on unbound ones) count with these operations.
// Every count saturates at one above the limit.
constexpr std::size_t expansion_limit = 4096;

constexpr std::size_t saturated_sum(std::size_t a, std::size_t b)
{
  return std::min(expansion_limit + 1, a + b);
}

constexpr std::size_t saturated_product(std::size_t a, std::size_t b)
{
  return b && a > expansion_limit / b ? expansion_limit + 1 : a * b;
}

// What the sequence rewriter and the matcher make of a sequence. The
// defaults are the cost of nothing, to which operands are added.
struct sequence_costt
{
  std::size_t terms = 0;   // copies of its operands
  std::size_t matches = 1; // alternative match points
  std::size_t span = 0;    // ticks of the longest match
  bool has_empty = false;  // some operand can match without a tick
  unsigned unbounded = 0;  // unbounded Boolean repetitions

  static constexpr sequence_costt boolean()
  {
    return {1, 1, 1};
  }

  // [->n] and [=n] may inspect every remaining tick. Do not multiply these
  // histories by another set of possible match points.
  static constexpr sequence_costt nonconsecutive(std::size_t count)
  {
    return {count, expansion_limit, expansion_limit};
  }

  bool excessive() const
  {
    return terms > expansion_limit || matches > expansion_limit;
  }

  // Another operand. Matches multiply, except for alternatives, and spans
  // overlap, except in a concatenation.
  void add(const sequence_costt &c, bool choice, bool concatenation = false)
  {
    terms = saturated_sum(terms, c.terms);
    matches = choice ? saturated_sum(matches, c.matches)
                     : saturated_product(matches, c.matches);
    span = concatenation ? span + c.span : std::max(span, c.span);
    has_empty |= c.has_empty;
    unbounded += c.unbounded;
  }

  // Sum n copies and m^n match paths for each allowed length n.
  sequence_costt repeated(std::size_t lo, std::size_t hi) const
  {
    sequence_costt result{0, 0, saturated_product(hi, span), lo == 0};
    std::size_t paths = 1;
    for(std::size_t n = 0; n <= hi && !result.excessive(); ++n)
    {
      if(n)
        paths = saturated_product(paths, matches);
      if(n < lo)
        continue;
      result.terms =
        saturated_sum(result.terms, n ? saturated_product(n, terms) : 1);
      result.matches = saturated_sum(result.matches, paths);
    }
    return result;
  }

  // The delay before the last operand of a concatenation. That operand
  // shares its first tick with the end of the delay.
  void delay(std::size_t ticks, bool after_operand)
  {
    span += ticks;
    if(after_operand && span)
      --span;
    span = std::min(span, expansion_limit + 1);
  }

  // Each endpoint of the containing sequence permits a fresh start of the
  // inner sequence at every tick through that endpoint.
  void within()
  {
    matches = saturated_product(matches, std::max<std::size_t>(1, span));
  }
};
} // namespace slang_to_ebmc

#endif
