#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/syntax/AllSyntax.h>
#include <verilog/sva_expr.h>

#include "slang_clock.h"
#include "slang_sva.h"

#include <functional>

namespace slang_to_ebmc
{
// Slang checks constantness and range after substituting assertion
// arguments. The written bound alone cannot identify this call's value.
bool parameterized_assertion(const syntax::SyntaxNode &node)
{
  for(auto *p = node.parent.get(); p; p = p->parent.get())
  {
    if(auto *s = p->as_if<syntax::SequenceDeclarationSyntax>())
      return s->portList && !s->portList->ports.empty();
    if(auto *s = p->as_if<syntax::PropertyDeclarationSyntax>())
      return s->portList && !s->portList->ports.empty();
  }
  return false;
}

namespace
{
using U = UnaryAssertionOperator;
using B = BinaryAssertionOperator;
using namespace syntax;
using parsing::TokenKind;

// Slang can attach the enclosing property spec or parentheses to the
// elaborated operator. Only unwrap syntax with the same semantics.
template <typename T>
const T *written_operator(const AssertionExpr &a)
{
  auto *n = a.syntax;
  while(n)
  {
    if(auto *spec = n->as_if<PropertySpecSyntax>())
      n = spec->expr;
    else if(auto *parens = n->as_if<ParenthesizedPropertyExprSyntax>();
            parens && !parens->matchList)
      n = parens->expr;
    else
      return n->as_if<T>();
  }
  return nullptr;
}

// The native indexed nexttime path retains the expression rather than
// folding it. Check the written number before relying on slang's uint32_t.
std::optional<unsigned> small_tick(const ExpressionSyntax &n)
{
  if(n.kind != SyntaxKind::IntegerLiteralExpression)
    return {};
  unsigned value = 0;
  for(char c : n.getFirstToken().rawText())
  {
    if(c == '_')
      continue;
    if(c < '0' || c > '9')
      return {};
    value = value * 10 + (c - '0');
    if(value > 4096)
      return {};
  }
  return value;
}

bool safe_selector(const SelectorSyntax &sel)
{
  if(auto *bit = sel.as_if<BitSelectSyntax>())
    return small_tick(*bit->expr).has_value();
  auto *range = sel.as_if<RangeSelectSyntax>();
  if(!range || range->kind != SyntaxKind::SimpleRangeSelect)
    return false;
  const auto lo = small_tick(*range->left), hi = small_tick(*range->right);
  return lo && hi && *lo <= *hi;
}

// A retry hands the design to the native sequence rewriter, which aborts on
// some empty matches (E16), and to the native matcher, whose alternatives
// the first pass bounds. Screen the written syntax with the first pass's
// reasons and its saturating budget (check_sequence, repeat_sequence).
// "Can match empty" follows the bridge (any operand), not native
// admits_empty, so retry and first pass reject the same shapes. One
// exception to the first pass: an unbounded Boolean star, which native
// bounds by the frames, counts once, and any expansion over it fails
// closed. Bound named bodies are screened through `bodies`; the flag marks a
// property whose initialized locals add a capture antecedent (one term).
using bodiest = std::map<SourceLocation, std::pair<const SyntaxNode *, bool>>;
const char *sequence_hazard(const SyntaxNode &root, const bodiest &bodies)
{
  constexpr std::size_t limit = 4096;
  struct costt
  {
    bool operand = false; // a sequence or property operand
    bool empty = false, unbounded = false;
    std::size_t terms = 0, matches = 1, span = 0;
  };
  const char *reason = nullptr;
  std::set<const SyntaxNode *> open;
  const auto fail = [&](const char *why)
  {
    if(!reason)
      reason = why;
  };
  const auto excessive = [&]()
  { fail("repetition expansion exceeds 4096 terms"); };
  const auto sum = [](std::size_t a, std::size_t b)
  { return std::min(limit + 1, a + b); };
  const auto product = [&](std::size_t a, std::size_t b)
  {
    if(b && a > limit / b)
      return excessive(), limit + 1;
    return a * b;
  };
  const auto check = [&](const costt &c)
  {
    if(c.terms > limit || c.matches > limit)
      excessive();
    return c;
  };
  // A written count or delay with a known constant value of at most 2^31 - 2:
  // a decimal literal, or a based one in a verified spelling (lowercase 'b,
  // 'sb, 'd or 'sd with plain binary or decimal digits, e.g. 32'sb1) with a
  // written size of at least 32 bits. Native keeps a literal's own type and
  // spelling (an unsized decimal from 2^31 is negative, an unsized signed
  // based one sign-extends its digits, 8'He reads as a real) and adds one
  // within that type. Delays only add span and alternatives, which the budget
  // bounds.
  const auto literal = [](const ExpressionSyntax &e) -> std::optional<std::uint64_t>
  {
    std::string_view digits;
    unsigned radix = 10, size = 0;
    const auto *v = e.as_if<IntegerVectorExpressionSyntax>();
    if(e.kind == SyntaxKind::IntegerLiteralExpression)
      digits = e.getFirstToken().rawText();
    else if(v)
    {
      for(char c : v->size.rawText())
      {
        if(c == '_')
          continue;
        if(c < '0' || c > '9')
          return {};
        size = std::min(size * 10 + unsigned(c - '0'), 33u); // only >= 32
      }
      const auto base = v->base.rawText();
      if(base == "'b" || base == "'sb")
        radix = 2;
      else if(base == "'d" || base == "'sd")
        radix = 10;
      else
        return {};
      digits = v->value.rawText();
    }
    else
      return {};
    std::uint64_t value = 0;
    bool any = false;
    for(char c : digits)
    {
      if(c == '_')
        continue;
      any = true;
      const unsigned d = c >= '0' && c <= '9' ? c - '0' : radix; // x, z, ?
      if(d >= radix)
        return {};
      value = value * radix + d;
      if(value > UINT32_MAX)
        return {}; // not representable: fails closed
    }
    if(!any || value > 0x7ffffffe || (v && size < 32)) // also 0'b0
      return {};
    return value;
  };
  const auto count = [&](const ExpressionSyntax &e) -> std::optional<unsigned>
  {
    const auto n = literal(e);
    if(n && *n <= limit)
      return unsigned(*n);
    fail(
      n || e.kind == SyntaxKind::IntegerLiteralExpression
        ? "repetition expansion exceeds 4096 terms"
        : "nonliteral repetition count");
    return {};
  };
  std::function<costt(const SyntaxNode &)> seq, walk;
  // A repetition of an operand with cost c.
  const auto repeat =
    [&](const SequenceRepetitionSyntax *r, costt c, bool boolean) -> costt
  {
    if(!r)
      return c;
    if(r->op.kind == TokenKind::Plus)
      return fail("unbounded or invalid repetition"), c;
    if(c.empty)
      fail("repeated sequence with empty match");
    if(r->op.kind == TokenKind::Equals || r->op.kind == TokenKind::MinusArrow)
    {
      auto *bit = r->selector ? r->selector->as_if<BitSelectSyntax>() : nullptr;
      auto n = bit ? count(*bit->expr) : std::nullopt;
      if(!boolean || !n || !*n)
        fail("nonconsecutive repetition count or operand");
      // Iteration may inspect every remaining tick (check_sequence).
      return {true, false, false, n ? *n : limit + 1, limit, limit};
    }
    std::optional<unsigned> lo, hi;
    bool unbounded = false, written_range = false;
    if(!r->selector)
      lo = 0, unbounded = true; // [*], same as [*0:$]
    else if(auto *bit = r->selector->as_if<BitSelectSyntax>())
      lo = hi = count(*bit->expr);
    else if(auto *range = r->selector->as_if<RangeSelectSyntax>();
            range && range->kind == SyntaxKind::SimpleRangeSelect)
    {
      written_range = true;
      lo = count(*range->left);
      if(range->right->getFirstToken().kind == TokenKind::Dollar)
        unbounded = true;
      else
        hi = count(*range->right);
    }
    else
      return fail("unbounded or invalid repetition"), c;
    if(!lo || (!unbounded && !hi))
      return c;
    if(unbounded)
    {
      // Native bounds [*n:$] by the remaining frames, which can be < n >= 2.
      if(*lo > 1)
        fail("unbounded or invalid repetition");
      if(!boolean || c.unbounded)
        excessive();
      return {true, *lo == 0, true, c.terms, c.matches, limit + 1};
    }
    if(*hi < *lo)
      return fail("unbounded or invalid repetition"), c;
    if(written_range && *hi == 0)
      fail("invalid or all-empty repetition range");
    if(c.unbounded)
      excessive();
    // Sum n copies and m^n match paths for each allowed length n.
    costt result{true, *lo == 0, false, 0, 0, std::min<std::size_t>(limit + 1, std::size_t{*hi} * c.span)};
    std::size_t paths = 1;
    for(unsigned n = 0; n <= *hi && !reason; ++n)
    {
      if(n)
        paths = product(paths, c.matches);
      if(n >= *lo)
      {
        result.terms = sum(result.terms, n ? product(n, c.terms) : 1);
        result.matches = sum(result.matches, paths);
        check(result);
      }
    }
    return result;
  };
  // A named body: a sequence matches like its body; a property costs what
  // its body does.
  const auto named = [&](const ExpressionSyntax &e, bool &is_named) -> costt
  {
    // The instance keeps the range of the name inside any parentheses.
    const ExpressionSyntax *name = &e;
    while(auto *p = name->as_if<ParenthesizedExpressionSyntax>())
      name = p->expression;
    auto it = bodies.find(name->sourceRange().start());
    is_named = it != bodies.end();
    const costt boolean{true, false, false, 1, 1, 1};
    if(!is_named || !open.insert(it->second.first).second)
      return boolean;
    const auto &body = *it->second.first;
    auto c = body.as_if<SequenceExprSyntax>() ? seq(body) : walk(body);
    open.erase(&body);
    if(it->second.second)
    {
      // The capture antecedent is a one-tick sequence operand.
      c.operand = true;
      c.terms = sum(c.terms, 1);
      c.span = std::max<std::size_t>(c.span, 1);
    }
    return c;
  };
  seq = [&](const SyntaxNode &n) -> costt
  {
    // Slang's event expressions are sequence syntax too; a clocking event
    // is not an operand.
    if(n.as_if<EventExpressionSyntax>())
      return costt{};
    if(auto *s = n.as_if<SimpleSequenceExprSyntax>())
    {
      bool is_named = false;
      const auto body = named(*s->expr, is_named);
      return check(repeat(s->repetition, body, !is_named));
    }
    if(auto *p = n.as_if<ParenthesizedSequenceExprSyntax>())
    {
      // A parenthesized one-cycle Boolean repeats like a Boolean.
      const auto c = seq(*p->expr);
      const bool boolean = !c.empty && !c.unbounded && c.terms == 1 &&
                           c.matches == 1 && c.span == 1;
      return check(repeat(p->repetition, c, boolean));
    }
    if(auto *d = n.as_if<DelayedSequenceExprSyntax>())
    {
      // Nested as native does: ((first ##d1 e1) ##d2 e2) ...
      std::optional<costt> lhs;
      if(d->first)
        lhs = seq(*d->first);
      for(auto *e : d->elements)
      {
        const auto rhs = seq(*e->expr);
        costt node{
          true,
          (lhs && lhs->empty) || rhs.empty,
          (lhs && lhs->unbounded) || rhs.unbounded,
          sum(lhs ? lhs->terms : 0, rhs.terms),
          product(lhs ? lhs->matches : 1, rhs.matches),
          (lhs ? lhs->span : 0) + rhs.span};
        auto *range = e->range ? e->range->as_if<RangeSelectSyntax>() : nullptr;
        // ##[m:n], and ##[+] or ##[*], which slang keeps without a range
        const bool shorthand = !e->range && !e->delayVal &&
                               (e->op.kind == TokenKind::Plus ||
                                e->op.kind == TokenKind::Star);
        const bool unbounded =
          shorthand ||
          (range && range->right->getFirstToken().kind == TokenKind::Dollar);
        if((range || shorthand) && node.empty)
          fail("empty sequence in ranged delay");
        std::size_t hi = 0;
        // The first pass rejects every unbounded delay (##[+], ##[*],
        // ##[m:$]); so does the retry.
        if(unbounded)
          fail("unbounded or invalid sequence delay");
        else if(range)
        {
          // Each value of the range is a separate match point.
          auto lo = literal(*range->left), up = literal(*range->right);
          if(!lo || !up || *up < *lo)
            fail("unbounded or invalid sequence delay");
          else
          {
            hi = std::min<std::uint64_t>(*up, limit + 1);
            node.matches = product(
              node.matches,
              std::min<std::uint64_t>(*up - *lo + 1, limit + 1));
          }
        }
        else if(e->delayVal)
        {
          // A fixed delay only adds span; a non-literal value saturates it,
          // which only a within can consume. A literal outside the rule
          // above fails closed.
          const ExpressionSyntax *written = e->delayVal;
          while(auto *paren = written->as_if<ParenthesizedExpressionSyntax>())
            written = paren->expression;
          auto n = literal(*written);
          if(
            !n && (written->kind == SyntaxKind::IntegerVectorExpression ||
                   written->as_if<LiteralExpressionSyntax>()))
            fail("unbounded or invalid sequence delay");
          hi = n ? std::min<std::uint64_t>(*n, limit + 1) : limit + 1;
        }
        // As check_sequence: add, take one for the shared tick, then clamp.
        node.span += hi;
        if(lhs && node.span)
          --node.span;
        node.span = std::min(node.span, limit + 1);
        lhs = check(node);
      }
      return lhs ? *lhs : costt{};
    }
    if(auto *b = n.as_if<BinarySequenceExprSyntax>())
    {
      const auto left = seq(*b->left), right = seq(*b->right);
      const bool choice = b->kind == SyntaxKind::OrSequenceExpr;
      costt c{
        true,
        left.empty || right.empty,
        left.unbounded || right.unbounded,
        sum(left.terms, right.terms),
        choice ? sum(left.matches, right.matches)
               : product(left.matches, right.matches),
        std::max(left.span, right.span)};
      // The guard of throughout lowers to a Boolean: only the sequence counts.
      if(b->kind == SyntaxKind::ThroughoutSequenceExpr)
        return check(right);
      // Each endpoint of the containing sequence permits a fresh start of
      // the inner sequence at every tick through that endpoint.
      if(b->kind == SyntaxKind::WithinSequenceExpr)
        c.matches = product(c.matches, std::max<std::size_t>(1, c.span));
      return check(c);
    }
    if(auto *f = n.as_if<FirstMatchSequenceExprSyntax>())
    {
      auto c = seq(*f->expr);
      if(c.empty)
        fail("empty sequence in first_match");
      return c;
    }
    if(auto *c = n.as_if<ClockingSequenceExprSyntax>())
      return seq(*c->expr);
    return costt{true, false, false, 1, 1, 1};
  };
  // Properties combine their sequence and property operands as the first
  // pass does: terms add up, matches multiply (add up for or and case). A
  // plain Boolean lowers to a bool there and is not counted, except where a
  // sequence is required (an implication's antecedent).
  const auto boolean_property = [&](const SyntaxNode &n)
  {
    auto *p = n.as_if<SimplePropertyExprSyntax>();
    auto *s = p ? p->expr->as_if<SimpleSequenceExprSyntax>() : nullptr;
    if(!s || s->repetition)
      return false;
    const ExpressionSyntax *name = s->expr;
    while(auto *q = name->as_if<ParenthesizedExpressionSyntax>())
      name = q->expression;
    return !bodies.count(name->sourceRange().start());
  };
  walk = [&](const SyntaxNode &n) -> costt
  {
    if(n.as_if<TimingControlSyntax>() || n.as_if<EventExpressionSyntax>())
      return costt{};
    if(n.as_if<SequenceExprSyntax>())
      return seq(n);
    if(boolean_property(n))
      return costt{};
    if(auto *cases = n.as_if<CasePropertyExprSyntax>())
    {
      // Each arm costs at least one term (check_sequence).
      costt total{true, false, false, 0, 0, 0};
      for(auto *item : cases->items)
      {
        const PropertyExprSyntax *arm = nullptr;
        if(auto *i = item->as_if<StandardPropertyCaseItemSyntax>())
          arm = i->expr;
        else if(auto *i = item->as_if<DefaultPropertyCaseItemSyntax>())
          arm = i->expr;
        if(!arm)
          continue;
        const auto a = walk(*arm);
        total.empty |= a.empty;
        total.unbounded |= a.unbounded;
        total.terms = sum(total.terms, std::max<std::size_t>(1, a.terms));
        total.matches = sum(total.matches, a.operand ? a.matches : 1);
        total.span = std::max(total.span, a.span);
      }
      return check(total);
    }
    const bool choice = n.kind == SyntaxKind::OrPropertyExpr;
    costt total{false, false, false, 0, choice ? 0u : 1u, 0};
    const auto add = [&](const costt &c)
    {
      if(!c.operand)
        return;
      total.operand = true;
      total.empty |= c.empty;
      total.unbounded |= c.unbounded;
      total.terms = sum(total.terms, c.terms);
      total.matches = choice ? sum(total.matches, c.matches)
                             : product(total.matches, c.matches);
      total.span = std::max(total.span, c.span);
    };
    auto *b = n.as_if<BinaryPropertyExprSyntax>();
    if(
      b && (n.kind == SyntaxKind::ImplicationPropertyExpr ||
            n.kind == SyntaxKind::FollowedByPropertyExpr))
    {
      auto *left = b->left->as_if<SimplePropertyExprSyntax>();
      add(left ? seq(*left->expr) : walk(*b->left));
      add(walk(*b->right));
    }
    else
      for(uint32_t i = 0; i < n.getChildCount(); ++i)
        if(auto *child = n.childNode(i))
          add(walk(*child));
    return total.operand ? check(total) : total;
  };
  walk(root);
  return reason;
}

// Charge the selector once, in addition to the combined cost of all
// arms. Use the same accounting before and after elaboration.
constexpr size_t case_cost = 1;

size_t interval_cost(size_t terms, size_t lo, size_t hi)
{
  // Each position copies the operand. Conversion adds lo leading next
  // operators and a triangular number inside the interval.
  const size_t n = hi - lo + 1;
  return n * terms + lo + n * (n - 1) / 2;
}

bool is_state(const AssertionExpr &a)
{
  auto *s = a.as_if<SimpleAssertionExpr>();
  if(!s || s->repetition)
    return false;
  if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
    return !call->isRecursiveProperty && is_state(call->body);
  return true;
}

// Followed-by needs every possible endpoint (IEEE 1800 16.12.9).
// In particular, sequence and/intersect can suppress pending alternatives
// after an earlier match, even when its consequent failed.
bool followed_by_sequence(const AssertionExpr &a)
{
  if(auto *s = a.as_if<SimpleAssertionExpr>())
  {
    if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
      return !s->repetition && !call->isRecursiveProperty &&
             followed_by_sequence(call->body);
    return !s->repetition ||
           (s->repetition->kind == SequenceRepetition::Consecutive &&
            s->repetition->range.max && s->repetition->range.min > 0);
  }
  if(auto *c = a.as_if<SequenceConcatExpr>())
    return std::all_of(
      c->elements.begin(),
      c->elements.end(),
      [](const auto &e)
      { return e.delay.max && followed_by_sequence(*e.sequence); });
  auto *b = a.as_if<BinaryAssertionExpr>();
  return b && b->op == B::Or && followed_by_sequence(b->left) &&
         followed_by_sequence(b->right);
}

bool fixed_completion(const AssertionExpr &a)
{
  if(auto *clock = a.as_if<ClockingAssertionExpr>())
    return fixed_completion(clock->expr);
  if(auto *s = a.as_if<SimpleAssertionExpr>())
  {
    if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
      return !s->repetition && !call->isRecursiveProperty &&
             fixed_completion(call->body);
    return !s->repetition;
  }
  auto *u = a.as_if<UnaryAssertionExpr>();
  return u &&
         (u->op == U::NextTime || u->op == U::SNextTime || u->op == U::Not) &&
         is_state(u->expr);
}

// ##n b or ##[m:n] b: it can fail only at its last frame.
bool delayed_state(const AssertionExpr &a)
{
  auto *c = a.as_if<SequenceConcatExpr>();
  return c && c->elements.size() == 1 && c->elements[0].delay.max &&
         is_state(*c->elements[0].sequence);
}

// Native aborts and disable iff are exact when every obligation is timed at
// the frame that decides it: ##n b or ##[m:n] b, or an implication with any
// antecedent and such a consequent. Native decides the rest (E23).
bool safe_disable(const AssertionExpr &a, bool abort = false)
{
  if(fixed_completion(a) || delayed_state(a))
    return true;
  if(const auto *simple = a.as_if<SimpleAssertionExpr>();
     simple && !simple->repetition)
    if(const auto *call = simple->expr.as_if<AssertionInstanceExpression>();
       call && !call->isRecursiveProperty && call->localVars.empty() &&
       call->body.as_if<BinaryAssertionExpr>())
      return safe_disable(call->body, abort);
  const auto *b = a.as_if<BinaryAssertionExpr>();
  if(
    !abort && b &&
    (b->op == B::OverlappedFollowedBy || b->op == B::NonOverlappedFollowedBy))
    return followed_by_sequence(b->left) &&
           (fixed_completion(b->right) || delayed_state(b->right));
  if(
    !b ||
    (b->op != B::OverlappedImplication && b->op != B::NonOverlappedImplication))
    return false;
  // A same-tick implication in the consequent adds no new endpoint.
  const auto *rhs = &b->right;
  while(auto *inner = rhs->as_if<BinaryAssertionExpr>())
  {
    if(inner->op != B::OverlappedImplication || !is_state(inner->left))
      return false;
    rhs = &inner->right;
  }
  return is_state(*rhs) || (rhs == &b->right && delayed_state(*rhs));
}

bool is_property(const AssertionExpr &a)
{
  if(auto *s = a.as_if<SimpleAssertionExpr>())
    return s->expr.type->isPropertyType();
  if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    if(b->op == B::And || b->op == B::Or)
      return is_property(b->left) || is_property(b->right);
    return b->op != B::Intersect && b->op != B::Within &&
           b->op != B::Throughout;
  }
  return a.as_if<UnaryAssertionExpr>() || a.as_if<AbortAssertionExpr>() ||
         a.as_if<ConditionalAssertionExpr>() || a.as_if<CaseAssertionExpr>() ||
         a.as_if<StrongWeakAssertionExpr>();
}
} // namespace

const SimpleAssertionExpr *state_predicate(const AssertionExpr &body)
{
  auto *s = body.as_if<SimpleAssertionExpr>();
  if(!s || s->repetition)
    return nullptr;
  bool pure = true;
  s->expr.visit(makeVisitor(
    [&](auto &, const CallExpression &) { pure = false; },
    [&](auto &, const AssertionInstanceExpression &) { pure = false; }));
  return pure ? s : nullptr;
}

bool declared_disable(const AssertionExpr &body)
{
  auto *s = body.as_if<SimpleAssertionExpr>();
  auto *call = s ? s->expr.as_if<AssertionInstanceExpression>() : nullptr;
  if(!call || !call->localVars.empty())
    return false;
  auto *clock = call->body.as_if<ClockingAssertionExpr>();
  return (clock ? clock->expr : call->body).as_if<DisableIffAssertionExpr>() !=
         nullptr;
}

// A negated timed implication is rewritten as followed-by. Iff uses each
// arm in both polarities, while not and an implies antecedent invert it.
// Track both term expansion and path-summed delay depth so deep nesting
// stays classified as unsafe while shallow expansion/compound-sequence cost
// guards can be distinguished on retry.
temporal_hazardt
temporal_hazard(const AssertionExpr &a, bool disabled, bool cover, bool retry)
{
  if(
    disabled && !retry &&
    !(cover ? followed_by_sequence(a) && !is_property(a) : safe_disable(a)))
    return {
      temporal_hazard_kindt::unsafe, "variable completion under disable iff"};
  temporal_hazardt result;
  const auto record = [&](temporal_hazard_kindt kind, const char *why)
  {
    if(kind > result.kind)
      result = {kind, why};
  };
  constexpr size_t limit = 4096;
  const auto sat_add = [](size_t x, size_t y) -> size_t
  {
    return x > limit || y > limit || x + y > limit ? limit + 1 : x + y;
  };
  const auto sat_mul = [](size_t x, size_t y) -> size_t
  {
    if(x == 0 || y == 0)
      return 0;
    return x > limit || y > limit || x > limit / y ? limit + 1 : x * y;
  };
  bool followed_by = false, unbounded = false;
  const auto repeat_depth =
    [&](size_t elem_depth, const SequenceRepetition &rep) -> size_t
  {
    // Nonconsecutive/goto and unbounded repetitions do not build a finite
    // chain of next operators in SVA_to_LTL (and sequence_hazard screens
    // their bounds independently).
    if(rep.kind != SequenceRepetition::Consecutive || !rep.range.max)
    {
      unbounded = true;
      return elem_depth;
    }
    if(*rep.range.max == 0)
      return 0;
    return sat_add(
      elem_depth, sat_mul(*rep.range.max - 1, sat_add(elem_depth, 1)));
  };
  struct costt
  {
    size_t terms = 1;
    size_t depth = 0;
  };
  bool expands = false, compound_sequence = false;
  const auto visit =
    [&](auto &&self, const AssertionExpr &expr, bool neg, bool both) -> costt
  {
    if(result.kind == temporal_hazard_kindt::unsafe)
      return {0, 0};
    costt c{1, 0};
    if(auto *s = expr.as_if<SimpleAssertionExpr>())
    {
      compound_sequence |= s->repetition.has_value();
      if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
      {
        if(call->isRecursiveProperty)
          c.depth = limit + 1;
        else
          c = self(self, call->body, neg, both);
      }
      if(s->repetition)
        c.depth = repeat_depth(c.depth, *s->repetition);
    }
    else if(auto *u = expr.as_if<UnaryAssertionExpr>())
    {
      unbounded |= !u->range && (u->op == U::Always || u->op == U::SEventually);
      c = self(self, u->expr, neg != (u->op == U::Not), both);
      if(u->range)
      {
        const auto *syntax =
          written_operator<UnarySelectPropertyExprSyntax>(*u);
        const size_t lo = u->range->min;
        if(
          !syntax || !syntax->selector ||
          (!safe_selector(*syntax->selector) &&
           !parameterized_assertion(*syntax)) ||
          !u->range->max || lo > *u->range->max || *u->range->max > limit)
        {
          record(temporal_hazard_kindt::unsafe, "unsafe temporal bound");
          return {0, 0};
        }
        expands = true;
        c.terms = interval_cost(c.terms, lo, *u->range->max);
        c.depth = sat_add(c.depth, *u->range->max);
      }
      else if(u->op == U::NextTime || u->op == U::SNextTime)
      {
        ++c.terms;
        c.depth = sat_add(c.depth, 1);
      }
    }
    else if(auto *b = expr.as_if<BinaryAssertionExpr>())
    {
      if(
        b->op == B::OverlappedFollowedBy || b->op == B::NonOverlappedFollowedBy)
      {
        followed_by = true;
        if(retry || !followed_by_sequence(b->left))
          record(temporal_hazard_kindt::unsafe, "followed-by");
      }
      unbounded |= b->op == B::Until || b->op == B::SUntil ||
                   b->op == B::UntilWith || b->op == B::SUntilWith;
      if(
        (neg || both) &&
        (b->op == B::OverlappedImplication ||
         b->op == B::NonOverlappedImplication) &&
        !is_state(b->left))
        record(temporal_hazard_kindt::unsafe, "negated timed implication");
      const bool iff = both || b->op == B::Iff;
      const auto left = self(self, b->left, neg != (b->op == B::Implies), iff);
      const auto right = self(self, b->right, neg, iff);
      c.terms = std::min(limit + 1, left.terms + right.terms);
      if(
        b->op == B::OverlappedImplication || b->op == B::OverlappedFollowedBy)
        c.depth = sat_add(left.depth, right.depth);
      else if(
        b->op == B::NonOverlappedImplication ||
        b->op == B::NonOverlappedFollowedBy)
        c.depth = sat_add(sat_add(left.depth, right.depth), 1);
      else
        c.depth = std::max(left.depth, right.depth);
      if(b->op == B::Iff)
      {
        expands = true;
        c.terms = std::min(limit + 1, c.terms * 2);
      }
    }
    else if(auto *cond = expr.as_if<ConditionalAssertionExpr>())
    {
      c = self(self, cond->ifExpr, neg, both);
      if(cond->elseExpr)
      {
        const auto other = self(self, *cond->elseExpr, neg, both);
        c.terms = std::min(limit + 1, c.terms + other.terms);
        c.depth = std::max(c.depth, other.depth);
      }
    }
    else if(auto *cases = expr.as_if<CaseAssertionExpr>())
    {
      c = {case_cost, 0};
      for(auto &item : cases->items)
      {
        const auto arm = self(self, *item.body, neg, both);
        c.terms = std::min(limit + 1, c.terms + arm.terms);
        c.depth = std::max(c.depth, arm.depth);
      }
      if(cases->defaultCase)
      {
        const auto arm = self(self, *cases->defaultCase, neg, both);
        c.terms = std::min(limit + 1, c.terms + arm.terms);
        c.depth = std::max(c.depth, arm.depth);
      }
    }
    else if(auto *ab = expr.as_if<AbortAssertionExpr>())
    {
      if(!retry && !safe_disable(ab->expr, true))
        record(
          temporal_hazard_kindt::unsafe,
          "variable completion under assertion abort");
      c = self(self, ab->expr, neg, both);
    }
    else if(auto *clk = expr.as_if<ClockingAssertionExpr>())
      c = self(self, clk->expr, neg, both);
    else if(auto *d = expr.as_if<DisableIffAssertionExpr>())
    {
      if(!retry && !safe_disable(d->expr))
        record(
          temporal_hazard_kindt::unsafe,
          "variable completion under disable iff");
      c = self(self, d->expr, neg, both);
    }
    else if(auto *concat = expr.as_if<SequenceConcatExpr>())
    {
      // A concatenation of fixed delays and state predicates has at most one
      // match point and linear cost; count its elements without marking it an
      // independently expanding sequence. Sum maximum delay and element span
      // along both fixed and compound concatenations.
      bool fixed = !concat->elements.empty();
      size_t span = 0;
      for(const auto &e : concat->elements)
      {
        if(
          !e.delay.max || e.delay.min != *e.delay.max || !is_state(*e.sequence))
          fixed = false;
        const auto elem = self(self, *e.sequence, neg, both);
        const size_t delay = e.delay.max ? *e.delay.max : e.delay.min;
        span = sat_add(span, sat_add(delay, elem.depth));
      }
      c.depth = span;
      if(fixed)
        c.terms = concat->elements.size();
      else
        compound_sequence = true;
    }
    else if(auto *match = expr.as_if<SequenceWithMatchExpr>())
    {
      compound_sequence = true;
      c = self(self, match->expr, neg, both);
      if(match->repetition)
        c.depth = repeat_depth(c.depth, *match->repetition);
    }
    else if(auto *first = expr.as_if<FirstMatchAssertionExpr>())
    {
      compound_sequence = true;
      c = self(self, first->seq, neg, both);
    }
    else if(auto *sw = expr.as_if<StrongWeakAssertionExpr>())
    {
      compound_sequence = true;
      c = self(self, sw->expr, neg, both);
    }
    else
    {
      compound_sequence = true;
      c.depth = limit + 1;
    }
    if(c.depth > limit)
    {
      record(
        temporal_hazard_kindt::unsafe,
        "temporal nesting deeper than 4096 cycles");
      return {0, 0};
    }
    if(c.terms > limit)
    {
      record(
        temporal_hazard_kindt::cost, "temporal expansion exceeds 4096 terms");
      return {limit + 1, c.depth};
    }
    return c;
  };
  visit(visit, a, cover, false);
  // Sequence matching on a finite prefix does not wrap at a lasso edge.
  if(followed_by && unbounded)
    record(temporal_hazard_kindt::unsafe, "unbounded followed-by property");
  // The sequence rewriter has its own budget. Decline a temporal
  // expansion that could replicate an independently expanding sequence.
  if(expands && compound_sequence)
    record(
      temporal_hazard_kindt::cost, "temporal expansion with compound sequence");
  return result;
}

namespace
{
// Record the earliest frame (from the attempt's start) of each system call
// in a, which starts at frame o, and return the earliest frame at which a
// match of a can end: o - 1 if it can be empty or a is not a known sequence.
// Every bound is a lower bound. Calls reached through anything not listed
// keep no entry.
int64_t history_walk(
  const AssertionExpr &a,
  int64_t o,
  std::map<const Expression *, uint32_t> &frames)
{
  const auto record = [&](const Expression &e)
  {
    e.visit(makeVisitor(
      [&](auto &, const CallExpression &call)
      {
        // A frame before the attempt's start counts as 0, which denies.
        const auto f = uint32_t(std::clamp<int64_t>(o, 0, UINT32_MAX));
        if(call.isSystemCall())
          if(auto [it, fresh] = frames.emplace(&call, f); !fresh)
            it->second = std::min(it->second, f);
      },
      [&](auto &, const AssertionInstanceExpression &) {}));
  };
  const auto walk = [&](const AssertionExpr &item, int64_t at)
  { return history_walk(item, at, frames); };
  if(auto *s = a.as_if<SimpleAssertionExpr>())
  {
    const int64_t times = s->repetition ? s->repetition->range.min : 1;
    auto *call = s->expr.as_if<AssertionInstanceExpression>();
    if(!call)
      record(s->expr);
    else if(!call->isRecursiveProperty)
    {
      const auto end = walk(call->body, o);
      return times == 0 ? o - 1 : end;
    }
    return call ? o - 1 : o + times - 1;
  }
  if(auto *c = a.as_if<SequenceConcatExpr>())
  {
    int64_t end = o;
    for(auto &e : c->elements)
      end = walk(*e.sequence, (&e == c->elements.data() ? o : end) + e.delay.min);
    return end;
  }
  if(auto *m = a.as_if<SequenceWithMatchExpr>())
  {
    const auto end = walk(m->expr, o);
    return m->repetition && m->repetition->range.min == 0 ? o - 1 : end;
  }
  if(auto *u = a.as_if<UnaryAssertionExpr>())
  {
    const bool next = u->op == U::NextTime || u->op == U::SNextTime;
    walk(u->expr, o + (u->range ? u->range->min : next ? 1 : 0));
  }
  else if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    const auto left = walk(b->left, o);
    const bool now = b->op == B::OverlappedImplication ||
                     b->op == B::OverlappedFollowedBy;
    const bool next = b->op == B::NonOverlappedImplication ||
                      b->op == B::NonOverlappedFollowedBy;
    // After an empty antecedent match, |=> starts at o, not o + 1.
    const auto right =
      walk(b->right, now || next ? std::max(o, left + (next ? 1 : 0)) : o);
    if(b->op == B::Throughout)
      return right;
    if(
      b->op == B::And || b->op == B::Or || b->op == B::Intersect ||
      b->op == B::Within)
      return std::min(left, right);
  }
  else if(auto *f = a.as_if<FirstMatchAssertionExpr>())
    return walk(f->seq, o);
  else if(auto *c = a.as_if<ClockingAssertionExpr>())
    return walk(c->expr, o);
  else if(auto *w = a.as_if<StrongWeakAssertionExpr>())
    walk(w->expr, o);
  else if(auto *ab = a.as_if<AbortAssertionExpr>())
  {
    record(ab->condition);
    walk(ab->expr, o);
  }
  else if(auto *cond = a.as_if<ConditionalAssertionExpr>())
  {
    record(cond->condition);
    walk(cond->ifExpr, o);
    if(cond->elseExpr)
      walk(*cond->elseExpr, o);
  }
  else if(auto *cases = a.as_if<CaseAssertionExpr>())
  {
    record(cases->expr);
    for(auto &item : cases->items)
    {
      for(auto *label : item.expressions)
        record(*label);
      walk(*item.body, o);
    }
    if(cases->defaultCase)
      walk(*cases->defaultCase, o);
  }
  else if(auto *d = a.as_if<DisableIffAssertionExpr>())
    walk(d->expr, o);
  return o - 1;
}
} // namespace

// A $past of a four-state operand is admitted only if every attempt reads a
// frame >= 0, so the native cold value 0 never stands in for X.
std::map<const Expression *, uint32_t> history_frames(const AssertionExpr &a)
{
  std::map<const Expression *, uint32_t> frames;
  history_walk(a, 0, frames);
  return frames;
}

void clock_auditt::require_single(const SourceManager &sources) const
{
  if(domain() == domaint::single)
    return;
  const auto at =
    location(sources, unresolved ? unresolved->first : clocks[1].location);
  throw ebmc_errort{}.with_exit_code(2).with_location(at)
    << "slang frontend: "
    << (unresolved ? unresolved->second +
                       " requires a verified pass-through, --slang-clock-mode "
                       "multi or --clock-gate-contract"
                   : "non-single-clock posedge not supported");
}

// Audit every timing control and clocking event across the elaborated design.
// The cycle model ticks every process in every frame, so an edge that cannot
// be traced to a top-level scalar input sets `unresolved`, never "no clock".
// `unrecognized` is the stricter allow-list of the four-state cycle model.
clock_auditt audit_clock_domains(Compilation &compilation)
{
  // The only driver of a signal, if that is another scalar signal. A null
  // source marks any other driver, or more than one.
  struct linkt
  {
    const Symbol *source;
    bool port;
  };
  std::set<const Symbol *> roots;
  std::map<const Symbol *, linkt> links;
  // References that only connect or drive a signal do not observe it.
  std::set<const Expression *> connections;
  const auto link = [&](const Symbol *to, const Expression *value, bool input)
  {
    const auto *ref = value ? &value->unwrapImplicitConversions() : nullptr;
    connections.insert(ref);
    const linkt from{
      scalar_clock_signal(ref),
      input && ref && ref->kind == ExpressionKind::NamedValue};
    if(auto [it, fresh] = links.emplace(to, from); !fresh)
      it->second = {};
  };
  const auto drive = [&](const Expression &target, const Expression *value)
  {
    connections.insert(&target);
    if(const auto *signal = scalar_clock_signal(&target))
      return link(signal, value, false);
    target.visit(makeVisitor(
      [&](auto &, const NamedValueExpression &e) { links[&e.symbol] = {}; },
      [&](auto &, const HierarchicalValueExpression &e)
      { links[&e.symbol] = {}; }));
  };
  auto link_visitor = makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        v.visitDefault(s);
    },
    [&](auto &v, const InstanceSymbol &instance)
    {
      for(const auto *p : instance.body.getPortList())
      {
        const auto *port = p->as_if<PortSymbol>();
        const auto *signal = port ? port->internalSymbol : nullptr;
        const bool scalar = signal && port->getType().getBitWidth() == 1;
        if(instance.isTopLevel())
        {
          if(scalar && port->direction == ArgumentDirection::In)
            roots.insert(signal);
          continue;
        }
        const auto *binding =
          port ? instance.getPortConnection(*port) : nullptr;
        const auto *actual = binding ? port_expression(*binding) : nullptr;
        if(!actual)
          continue;
        if(port->direction != ArgumentDirection::In)
        {
          if(const auto *net = scalar_clock_signal(actual);
             net && scalar && port->direction == ArgumentDirection::Out &&
             signal->as_if<ValueSymbol>())
          {
            connections.insert(actual);
            if(auto [it, fresh] = links.emplace(net, linkt{signal, false});
               !fresh)
              it->second = {};
          }
          else
            drive(*actual, nullptr);
        }
        else if(scalar)
          link(signal, actual, true);
      }
      v.visitDefault(instance);
    },
    [&](auto &, const PrimitiveInstanceSymbol &gate)
    {
      for(const auto *e : gate.getPortConnections())
        if(e)
          if(const auto *a = e->as_if<AssignmentExpression>())
            drive(a->left(), nullptr);
    },
    [&](auto &, const NetSymbol &net)
    {
      if(net.getInitializer())
        link(&net, net.getInitializer(), false);
    },
    [&](auto &, const ContinuousAssignSymbol &assign)
    {
      if(const auto *a = assign.getAssignment().as_if<AssignmentExpression>())
        drive(
          a->left(),
          assign.getDelay() || a->timingControl ? nullptr : &a->right());
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(link_visitor);

  // Follow single drivers to a top-level input that has no driver itself.
  // The flag tells whether every step is an input port connection.
  const auto resolve =
    [&](const Symbol *signal) -> std::pair<const Symbol *, bool>
  {
    bool ports = true;
    for(std::set<const Symbol *> seen; signal && seen.insert(signal).second;)
    {
      const auto it = links.find(signal);
      if(it == links.end())
        return {roots.count(signal) ? signal : nullptr, ports};
      if(roots.count(signal))
        break;
      ports &= it->second.port;
      signal = it->second.source;
    }
    return {nullptr, false};
  };

  clock_auditt result;
  const auto mark_unrecognized = [&](SourceLocation at)
  {
    if(!result.unrecognized)
    {
      result.unrecognized = true;
      result.unrecognized_at = at;
    }
  };
  const auto mark_unresolved = [&](SourceLocation at, std::string why)
  {
    mark_unrecognized(at);
    if(!result.unresolved)
      result.unresolved.emplace(at, std::move(why));
  };
  const auto record_edge =
    [&](EdgeKind edge, const Symbol *sig, SourceLocation at)
  {
    const auto [root, ports] = resolve(sig);
    if(!root)
      return mark_unresolved(
        at,
        sig ? "derived clock " + sig->getHierarchicalPath()
            : "derived clock expression");
    if(edge != EdgeKind::PosEdge || !ports)
      mark_unrecognized(at);
    for(const auto &existing : result.clocks)
      if(existing.edge == edge && existing.symbol == root)
        return;
    // Two distinct edges suffice for the model choice and its diagnostic.
    if(result.clocks.size() < 2)
      result.clocks.push_back({edge, root, std::string(root->name), at});
  };
  const auto record_clock_event = [&](const TimingControl &timing)
  {
    const auto at = timing.sourceRange.start();
    const auto *ev = timing.as_if<SignalEventControl>();
    if(const auto *sig = process_edge(timing))
      record_edge(EdgeKind::PosEdge, sig, at);
    else if(
      ev && ev->edge == EdgeKind::NegEdge && !ev->iffCondition &&
      ev->expr.type->getBitWidth() == 1)
      record_edge(
        ev->edge,
        scalar_clock_signal(&ev->expr.unwrapImplicitConversions()),
        at);
    else if(ev && (ev->iffCondition || ev->edge == EdgeKind::BothEdges))
      mark_unresolved(at, "qualified or dual-edge clock");
    else if(ev && ev->edge != EdgeKind::None)
      mark_unresolved(at, "derived clock expression");
    else
      mark_unrecognized(at);
  };

  std::vector<std::pair<const Symbol *, SourceLocation>> reads;
  const auto read = [&](const ValueExpressionBase &e)
  {
    if(!connections.count(&e))
      reads.emplace_back(&e.symbol, e.sourceRange.start());
  };
  std::set<const SubroutineSymbol *> visited_subs;
  auto audit_visitor = makeVisitor(
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        v.visitDefault(s);
    },
    [&](auto &v, const TimedStatement &s)
    {
      const auto reset = async_reset(s, true);
      if(!reset)
        return v.visitDefault(s);
      const auto at = s.timing.sourceRange.start();
      record_edge(reset->edge->edge, reset->clock, at);
      // A cycle covers a reset edge only if the process does nothing else
      // on that edge, and the reset itself can only change with the inputs.
      if(!reset->governed)
        mark_unresolved(
          at, "asynchronous reset process with updates outside its reset test");
      for(const auto *signal : reset->resets)
        if(const auto [root, ports] = resolve(signal);
           !root || !ports || root == resolve(reset->clock).first)
          mark_unresolved(
            at, "derived asynchronous reset " + signal->getHierarchicalPath());
      s.stmt.visit(v);
    },
    [&](auto &, const ImplicitEventControl &) {},
    [&](auto &v, const DelayControl &t) { v.visitDefault(t); },
    [&](auto &v, const Delay3Control &t) { v.visitDefault(t); },
    [&](auto &v, const SignalEventControl &ev)
    {
      if(ev.edge == EdgeKind::None)
        return v.visitDefault(ev);
      record_clock_event(ev);
      if(ev.iffCondition)
        ev.iffCondition->visit(v);
    },
    [&](auto &, const NamedValueExpression &e) { read(e); },
    [&](auto &, const HierarchicalValueExpression &e) { read(e); },
    [&](auto &, const EventListControl &list)
    {
      // A matched asynchronous reset was consumed by the TimedStatement
      // visitor. Any other list with an edge has no single clock.
      if(!level_sensitive(list))
        mark_unresolved(
          list.sourceRange.start(),
          "event list without a matching asynchronous reset test");
    },
    [&](auto &v, const std::derived_from<TimingControl> auto &t)
    {
      mark_unrecognized(t.sourceRange.start());
      v.visitDefault(t);
    },
    [&](auto &v, const ClockingAssertionExpr &c)
    {
      record_clock_event(c.clocking);
      c.expr.visit(v);
    },
    [&](auto &, const ClockingEventExpression &e)
    { record_clock_event(e.timingControl); },
    [&](auto &, const ClockingBlockSymbol &b)
    {
      if(b.isGlobal || !b.isDefault)
        mark_unrecognized(b.location);
      record_clock_event(b.getEvent());
    },
    [&](auto &v, const CheckerInstanceSymbol &c)
    {
      mark_unrecognized(c.location);
      v.visitDefault(c);
    },
    [&](auto &v, const ProceduralCheckerStatement &s)
    {
      mark_unrecognized(s.sourceRange.start());
      v.visitDefault(s);
    },
    [&](auto &v, const CallExpression &call)
    {
      if(call.isSystemCall())
      {
        const auto name = call.getSubroutineName();
        if(
          name == "$global_clock" ||
          (name.size() >= 5 && name.substr(name.size() - 5) == "_gclk"))
          mark_unrecognized(call.sourceRange.start());
      }
      else if(const auto *sub = std::get<const SubroutineSymbol *>(call.subroutine))
        if(visited_subs.insert(sub).second)
          sub->visit(v);
      v.visitDefault(call);
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(audit_visitor);

  // A cycle has no level of its own clock: the value before the edge, seen
  // by a sampled property, differs from the value after it.
  if(result.domain() == clock_auditt::domaint::single && !result.clocks.empty())
    for(const auto &[signal, at] : reads)
      if(resolve(signal).first == result.clocks.front().symbol)
      {
        mark_unresolved(
          at, "clock " + signal->getHierarchicalPath() + " read as data");
        break;
      }

  if(
    result.clocks.size() == 2 &&
    result.clocks[0].symbol == result.clocks[1].symbol)
    for(auto &clock : result.clocks)
      clock.label.insert(
        0, clock.edge == EdgeKind::PosEdge ? "posedge " : "negedge ");
  return result;
}

// On a whole-design retry, recheck each bound property in its own
// clocking scope even if the original gap preceded its declaration.
void temporal_retryt::bind(
  Compilation &compilation,
  const SourceManager &sources,
  bool single_clock)
{
  const Scope *scope = nullptr;
  auto visit_scope = [&](auto &v, const auto &s)
  {
    const auto *previous = scope;
    scope = &s;
    v.visitDefault(s);
    scope = previous;
  };
  auto visitor = makeVisitor(
    [&](auto &v, const InstanceBodySymbol &s) { visit_scope(v, s); },
    [&](auto &v, const GenerateBlockSymbol &s)
    {
      if(!s.isUninstantiated)
        visit_scope(v, s);
    },
    [&](auto &v, const ConcurrentAssertionStatement &s)
    {
      bodiest bodies;
      auto named = makeVisitor(
        [&](auto &self, const AssertionInstanceExpression &call)
        {
          if(auto *d = call.symbol.getSyntax())
          {
            if(auto *seq = d->as_if<SequenceDeclarationSyntax>())
              bodies.emplace(
                call.sourceRange.start(), std::pair{seq->seqExpr, false});
            else if(auto *prop = d->as_if<PropertyDeclarationSyntax>())
            {
              bool capture = false;
              for(const auto *var : prop->variables)
                for(const auto *decl : var->declarators)
                  capture |= decl->initializer != nullptr;
              bodies.emplace(
                call.sourceRange.start(),
                std::pair{
                  static_cast<const SyntaxNode *>(prop->propertySpec),
                  capture});
            }
          }
          self.visitDefault(call);
        });
      s.propertySpec.visit(named);
      if(auto *stmt = s.syntax ? s.syntax->as_if<ConcurrentAssertionStatementSyntax>() : nullptr)
        if(auto *reason = sequence_hazard(*stmt->propertySpec, bodies))
          throw ebmc_errort{}.with_exit_code(2).with_location(
            location(sources, s.sourceRange.start()))
            << "slang frontend: " << reason << " not supported";
      const auto &spec = s.propertySpec;
      const bool cover = s.assertionKind == AssertionKind::CoverProperty ||
                         s.assertionKind == AssertionKind::CoverSequence;
      const auto *clock = spec.as_if<ClockingAssertionExpr>();
      const auto &body = clock ? clock->expr : spec;
      const auto *dis = body.as_if<DisableIffAssertionExpr>();
      if(
        const auto hazard = temporal_hazard(
          dis ? dis->expr : body,
          dis || (scope && compilation.getDefaultDisable(*scope) &&
                  !declared_disable(body)),
          cover,
          true))
      {
        if(hazard.kind == temporal_hazard_kindt::cost && single_clock)
        {
          if(!cost_warning)
            cost_warning = {s.sourceRange.start(), hazard.reason};
        }
        else
          throw ebmc_errort{}.with_exit_code(2).with_location(
            location(sources, s.sourceRange.start()))
            << "slang frontend: " << hazard.reason << " on retry";
      }
      if(s.syntax)
        checked.insert(s.syntax);
      v.visitDefault(s);
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(visitor);
}

// Missing iterations and children have no bound assertion. Inspect only
// the current property's syntax.
const char *temporal_retryt::unsafe(
  const syntax::SyntaxNode &n,
  const std::set<std::string_view> &declarations) const
{
  using K = syntax::SyntaxKind;
  const char *unverified_property = "unverified temporal property on retry";
  if(n.kind == K::FollowedByPropertyExpr)
    return unverified_property;
  if(auto *u = n.as_if<syntax::UnarySelectPropertyExprSyntax>())
    return u->selector && !safe_selector(*u->selector) ? unverified_property
                                                       : nullptr;
  auto *stmt = n.as_if<syntax::ConcurrentAssertionStatementSyntax>();
  if(!stmt || checked.count(&n))
    return nullptr;
  // Native decides abort exactness itself (E23); only E16 stays a hazard.
  if(auto *reason = sequence_hazard(*stmt->propertySpec, {}))
    return reason;
  bool neg =
    n.kind == K::CoverPropertyStatement || n.kind == K::CoverSequenceStatement;
  bool implication = false, timed = false, unverified = false;
  bool expands = false;
  const auto visit = [&](auto &&self, const syntax::SyntaxNode &item) -> size_t
  {
    size_t terms = item.kind == K::CasePropertyExpr ? case_cost : 0;
    for(uint32_t i = 0; i < item.getChildCount(); ++i)
      if(auto *child = item.childNode(i))
      {
        terms += self(self, *child);
        if(terms > 4096)
          return 4097;
      }
    auto k = item.kind;
    if(auto *id = item.as_if<syntax::IdentifierNameSyntax>())
      unverified |= declarations.count(id->identifier.valueText()) != 0;
    if(auto *u = item.as_if<syntax::UnarySelectPropertyExprSyntax>())
    {
      expands = true;
      if(!u->selector || !safe_selector(*u->selector))
        return 4097;
      if(auto *r = u->selector->as_if<syntax::RangeSelectSyntax>())
      {
        const auto lo = *small_tick(*r->left), hi = *small_tick(*r->right);
        terms = interval_cost(terms, lo, hi);
      }
      else
        terms += *small_tick(*u->selector->as<syntax::BitSelectSyntax>().expr);
    }
    if(auto *u = item.as_if<syntax::UnaryPropertyExprSyntax>())
    {
      if(u->op.rawText() == "nexttime" || u->op.rawText() == "s_nexttime")
        ++terms;
      neg |= u->op.rawText() == "not";
    }
    neg |= k == K::IffPropertyExpr || k == K::ImpliesPropertyExpr;
    implication |=
      k == K::ImplicationPropertyExpr || k == K::FollowedByPropertyExpr;
    timed |= k == K::DelayedSequenceExpr || k == K::SequenceRepetition ||
             k == K::SequenceMatchList || k == K::FirstMatchSequenceExpr ||
             item.as_if<syntax::BinarySequenceExprSyntax>();
    if(k == K::IffPropertyExpr)
    {
      expands = true;
      terms *= 2;
    }
    if(k == K::SimpleSequenceExpr)
      terms = std::max<size_t>(terms, 1);
    return terms;
  };
  const auto cost = visit(visit, *stmt->propertySpec);
  return cost > 4096 || unverified || (neg && implication && timed) ||
             (expands && timed)
           ? unverified_property
           : nullptr;
}

// Slang stores the default separately and visits it last. Both the
// instance-numbering pass and lowering need the original arm order.
std::vector<CaseAssertionExpr::ItemGroup> sva_lowerert::ordered_case(
  const CaseAssertionExpr &cases,
  SourceLocation at) const
{
  const auto *written = written_operator<CasePropertyExprSyntax>(cases);
  if(!written)
    ctx.gap(at, "property case syntax");
  std::vector<CaseAssertionExpr::ItemGroup> result;
  auto group = cases.items.begin();
  auto *fallback = cases.defaultCase;
  for(const auto *item : written->items)
  {
    if(item->as_if<syntax::DefaultPropertyCaseItemSyntax>())
    {
      if(!fallback)
        ctx.gap(at, "property case default");
      result.push_back({{}, fallback});
      fallback = nullptr;
    }
    else
    {
      if(group == cases.items.end() || group->expressions.empty())
        ctx.gap(at, "property case items");
      result.push_back(*group++);
    }
  }
  if(group != cases.items.end() || fallback)
    ctx.gap(at, "property case count");
  return result;
}

// Declaration templates and bound properties use the same operator IDs.
// Only bound properties check and evaluate the selected interval.
irep_idt sva_lowerert::unary_property_id(U op, const SelectorSyntax *selector)
{
  if(!selector)
    return op == U::Not           ? ID_sva_not
           : op == U::NextTime    ? ID_sva_nexttime
           : op == U::SNextTime   ? ID_sva_s_nexttime
           : op == U::Always      ? ID_sva_always
           : op == U::SEventually ? ID_sva_s_eventually
                                  : ID_nil;
  if(selector->as_if<BitSelectSyntax>())
    return op == U::NextTime    ? ID_sva_indexed_nexttime
           : op == U::SNextTime ? ID_sva_indexed_s_nexttime
                                : ID_nil;
  return op == U::Always        ? ID_sva_ranged_always
         : op == U::SAlways     ? ID_sva_s_always
         : op == U::Eventually  ? ID_sva_eventually
         : op == U::SEventually ? ID_sva_ranged_s_eventually
                                : ID_nil;
}

irep_idt sva_lowerert::binary_property_id(B op)
{
  return op == B::And          ? ID_sva_and
         : op == B::Or         ? ID_sva_or
         : op == B::Implies    ? ID_sva_implies
         : op == B::Iff        ? ID_sva_iff
         : op == B::Until      ? ID_sva_until
         : op == B::SUntil     ? ID_sva_s_until
         : op == B::UntilWith  ? ID_sva_until_with
         : op == B::SUntilWith ? ID_sva_s_until_with
                               : ID_nil;
}

irep_idt sva_lowerert::abort_id(const AbortAssertionExpr &op)
{
  const bool accept = op.action == AbortAssertionExpr::Accept;
  return op.isSync ? (accept ? ID_sva_sync_accept_on : ID_sva_sync_reject_on)
                   : (accept ? ID_sva_accept_on : ID_sva_reject_on);
}

std::optional<exprt> sva_lowerert::temporal_property(
  const AssertionExpr &a,
  AssertionKind kind,
  SourceLocation at) const
{
  const auto property = [&](const AssertionExpr &item)
  { return assertion_expr(item, kind, false); };
  const verilog_sva_property_typet t;
  if(auto *u = a.as_if<UnaryAssertionExpr>())
  {
    const auto op = u->op;
    // Keep the compound-sequence guard. A repetition of a Boolean term
    // carries its explicit strength through the ordinary property path.
    if(const auto *sw = u->expr.as_if<StrongWeakAssertionExpr>();
       op == U::Not && sw)
    {
      const auto *term = sw->expr.as_if<SimpleAssertionExpr>();
      if(!term || !term->repetition)
        ctx.gap(at, "nested assertion strength under negation");
    }
    if(!u->range)
    {
      const auto id = unary_property_id(op);
      if(id == ID_nil)
        ctx.gap(at, "unbounded property operator");
      return node(id, t, {property(u->expr)});
    }
    const auto *syntax = written_operator<UnarySelectPropertyExprSyntax>(*u);
    if(
      !syntax || !syntax->selector ||
      (!safe_selector(*syntax->selector) &&
       !parameterized_assertion(*syntax)) ||
      !u->range->max || *u->range->max < u->range->min)
      ctx.gap(at, "unsafe temporal bound");
    const auto lo = u->range->min, hi = *u->range->max;
    const auto id = unary_property_id(op, syntax->selector);
    if(op == U::NextTime || op == U::SNextTime)
    {
      auto *index = syntax->selector->as_if<syntax::BitSelectSyntax>();
      if(!index || lo != hi)
        ctx.gap(at, "nexttime index");
      return node(id, t, {delay_bound(*index->expr, lo), property(u->expr)});
    }
    auto *r = syntax->selector->as_if<syntax::RangeSelectSyntax>();
    if(!r || id == ID_nil)
      ctx.gap(at, "property interval");
    delay_bound(*r->left, lo);
    delay_bound(*r->right, hi);
    return node(
      id,
      t,
      {from_integer(lo, natural_typet{}),
       from_integer(hi, natural_typet{}),
       property(u->expr)});
  }
  if(auto *b = a.as_if<BinaryAssertionExpr>())
  {
    if(!is_property(a))
      return {};
    const auto id = binary_property_id(b->op);
    if(id != ID_nil)
      return node(id, t, {property(b->left), property(b->right)});
  }
  if(auto *cond = a.as_if<ConditionalAssertionExpr>())
    return node(
      ID_sva_if,
      t,
      {boolean(exprs.expression(cond->condition)),
       property(cond->ifExpr),
       cond->elseExpr ? property(*cond->elseExpr) : nil_exprt{}});
  if(auto *cases = a.as_if<CaseAssertionExpr>())
  {
    const auto value = [&](const Expression &e)
    {
      auto v = exprs.expression(e);
      if(
        exprs.aggregate_kind(e, v) ||
        v.type().get(ID_C_verilog_type) == ID_verilog_enum)
        ctx.gap(at, "aggregate property case");
      return v;
    };
    auto selector = value(cases->expr);
    exprt items;
    for(const auto &arm : ordered_case(*cases, at))
    {
      exprt item{ID_case_item};
      exprt patterns{
        arm.expressions.empty() ? ID_default : irep_idt{"patterns"}};
      for(const auto *label : arm.expressions)
      {
        auto pattern = value(*label);
        if(pattern.type() != selector.type())
          ctx.gap(at, "property case label conversion");
        patterns.add_to_operands(std::move(pattern));
      }
      item.add_to_operands(std::move(patterns), property(*arm.body));
      items.add_to_operands(std::move(item));
    }
    return sva_case_exprt{std::move(selector), std::move(items)};
  }
  if(auto *abort = a.as_if<AbortAssertionExpr>())
  {
    return node(
      abort_id(*abort),
      t,
      {disable_condition(abort->condition), property(abort->expr)});
  }
  return {};
}
} // namespace slang_to_ebmc
