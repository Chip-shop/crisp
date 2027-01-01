#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <slang/syntax/AllSyntax.h>
#include <verilog/sva_expr.h>

#include "slang_clock.h"
#include "slang_sva.h"
#include "slang_sva_cost.h"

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

// A written count or delay with a known constant value of at most 2^31 - 2:
// a decimal literal, or a based one in a verified spelling (lowercase 'b,
// 'sb, 'd or 'sd with plain binary or decimal digits, e.g. 32'sb1) with a
// written size of at least 32 bits. Native keeps a literal's own type and
// spelling (an unsized decimal from 2^31 is negative, an unsized signed
// based one sign-extends its digits, 8'He reads as a real) and adds one
// within that type. Delays only add span and alternatives, which the budget
// bounds.
std::optional<std::uint64_t> written_count(const ExpressionSyntax &e)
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
}

class sequence_screent
{
public:
  explicit sequence_screent(const bodiest &bodies) : bodies(bodies)
  {
  }

  const char *hazard(const SyntaxNode &property)
  {
    walk(property);
    return reason;
  }

private:
  struct costt : sequence_costt
  {
    // A sequence or property operand, not a plain Boolean or an event.
    bool operand = false;
    costt() = default;
    costt(const sequence_costt &c) : sequence_costt(c), operand(true)
    {
    }
  };

  const bodiest &bodies;
  std::set<const SyntaxNode *> open;
  const char *reason = nullptr; // the first one

  void fail(const char *why)
  {
    if(!reason)
      reason = why;
  }
  void excessive()
  {
    fail("repetition expansion exceeds 4096 terms");
  }
  costt check(const costt &c)
  {
    if(c.excessive())
      excessive();
    return c;
  }

  static const ExpressionSyntax &unparenthesized(const ExpressionSyntax &e)
  {
    const auto *inner = &e;
    while(auto *p = inner->as_if<ParenthesizedExpressionSyntax>())
      inner = p->expression;
    return *inner;
  }

  std::optional<unsigned> count(const ExpressionSyntax &);
  costt repeat(const SequenceRepetitionSyntax *, const costt &, bool boolean);
  costt named(const ExpressionSyntax &, bool &is_named);
  costt delayed(const DelayedSequenceExprSyntax &);
  std::size_t delay(const DelayedSequenceElementSyntax &, costt &);
  costt binary(const BinarySequenceExprSyntax &);
  costt sequence(const SyntaxNode &);
  bool boolean_property(const SyntaxNode &) const;
  costt cases(const CasePropertyExprSyntax &);
  costt walk(const SyntaxNode &);
};

std::optional<unsigned> sequence_screent::count(const ExpressionSyntax &e)
{
  const auto n = written_count(e);
  if(n && *n <= expansion_limit)
    return unsigned(*n);
  if(n || e.kind == SyntaxKind::IntegerLiteralExpression)
    excessive();
  else
    fail("nonliteral repetition count");
  return {};
}

// A repetition of an operand with cost c.
sequence_screent::costt sequence_screent::repeat(
  const SequenceRepetitionSyntax *r,
  const costt &c,
  bool boolean)
{
  if(!r)
    return c;
  if(r->op.kind == TokenKind::Plus)
    return fail("unbounded or invalid repetition"), c;
  if(c.has_empty)
    fail("repeated sequence with empty match");
  if(r->op.kind == TokenKind::Equals || r->op.kind == TokenKind::MinusArrow)
  {
    auto *bit = r->selector ? r->selector->as_if<BitSelectSyntax>() : nullptr;
    auto n = bit ? count(*bit->expr) : std::nullopt;
    if(!boolean || !n || !*n)
      fail("nonconsecutive repetition count or operand");
    return sequence_costt::nonconsecutive(n ? *n : expansion_limit + 1);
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
    return sequence_costt{c.terms, c.matches, expansion_limit + 1, *lo == 0, 1};
  }
  if(*hi < *lo)
    return fail("unbounded or invalid repetition"), c;
  if(written_range && *hi == 0)
    fail("invalid or all-empty repetition range");
  if(c.unbounded)
    excessive();
  return check(c.repeated(*lo, *hi));
}

// A named body: a sequence matches like its body; a property costs what
// its body does.
sequence_screent::costt
sequence_screent::named(const ExpressionSyntax &e, bool &is_named)
{
  // The instance keeps the range of the name inside any parentheses.
  auto it = bodies.find(unparenthesized(e).sourceRange().start());
  is_named = it != bodies.end();
  if(!is_named || !open.insert(it->second.first).second)
    return sequence_costt::boolean();
  const auto &body = *it->second.first;
  auto c = body.as_if<SequenceExprSyntax>() ? sequence(body) : walk(body);
  open.erase(&body);
  if(it->second.second)
  {
    // The capture antecedent is a one-tick sequence operand.
    c.operand = true;
    c.terms = saturated_sum(c.terms, 1);
    c.span = std::max<std::size_t>(c.span, 1);
  }
  return c;
}

// The largest number of ticks before an element. A range multiplies the
// matches of the node.
std::size_t
sequence_screent::delay(const DelayedSequenceElementSyntax &e, costt &node)
{
  constexpr std::uint64_t most = expansion_limit + 1;
  auto *range = e.range ? e.range->as_if<RangeSelectSyntax>() : nullptr;
  // ##[m:n], and ##[+] or ##[*], which slang keeps without a range
  const bool shorthand =
    !e.range && !e.delayVal &&
    (e.op.kind == TokenKind::Plus || e.op.kind == TokenKind::Star);
  if((range || shorthand) && node.has_empty)
    fail("empty sequence in ranged delay");
  // The first pass rejects every unbounded delay (##[+], ##[*],
  // ##[m:$]); so does the retry.
  if(
    shorthand ||
    (range && range->right->getFirstToken().kind == TokenKind::Dollar))
    fail("unbounded or invalid sequence delay");
  else if(range)
  {
    // Each value of the range is a separate match point.
    const auto lo = written_count(*range->left);
    const auto up = written_count(*range->right);
    if(lo && up && *lo <= *up)
    {
      node.matches =
        saturated_product(node.matches, std::min(*up - *lo + 1, most));
      return std::min(*up, most);
    }
    fail("unbounded or invalid sequence delay");
  }
  else if(e.delayVal)
  {
    // A fixed delay only adds span; a non-literal value saturates it,
    // which only a within can consume. A literal outside the rule
    // of written_count fails closed.
    const auto &written = unparenthesized(*e.delayVal);
    const auto n = written_count(written);
    if(
      !n && (written.kind == SyntaxKind::IntegerVectorExpression ||
             written.as_if<LiteralExpressionSyntax>()))
      fail("unbounded or invalid sequence delay");
    return std::min(n.value_or(most), most);
  }
  return 0;
}

sequence_screent::costt
sequence_screent::delayed(const DelayedSequenceExprSyntax &d)
{
  // Nested as native does: ((first ##d1 e1) ##d2 e2) ...
  std::optional<costt> lhs;
  if(d.first)
    lhs = sequence(*d.first);
  for(auto *e : d.elements)
  {
    const auto rhs = sequence(*e->expr);
    costt node = lhs ? *lhs : costt{};
    node.operand = true;
    node.add(rhs, false, true);
    if(node.matches > expansion_limit)
      excessive();
    const auto ticks = delay(*e, node);
    node.delay(ticks, lhs.has_value());
    lhs = check(node);
  }
  return lhs ? *lhs : costt{};
}

sequence_screent::costt
sequence_screent::binary(const BinarySequenceExprSyntax &b)
{
  const auto left = sequence(*b.left), right = sequence(*b.right);
  sequence_costt c = left;
  c.add(right, b.kind == SyntaxKind::OrSequenceExpr);
  // The guard of throughout lowers to a Boolean: only the sequence counts.
  if(b.kind == SyntaxKind::ThroughoutSequenceExpr)
  {
    if(c.matches > expansion_limit)
      excessive();
    return check(right);
  }
  if(b.kind == SyntaxKind::WithinSequenceExpr)
    c.within();
  return check(c);
}

sequence_screent::costt sequence_screent::sequence(const SyntaxNode &n)
{
  // Slang's event expressions are sequence syntax too; a clocking event
  // is not an operand.
  if(n.as_if<EventExpressionSyntax>())
    return {};
  if(auto *s = n.as_if<SimpleSequenceExprSyntax>())
  {
    bool is_named = false;
    const auto body = named(*s->expr, is_named);
    return check(repeat(s->repetition, body, !is_named));
  }
  if(auto *p = n.as_if<ParenthesizedSequenceExprSyntax>())
  {
    // A parenthesized one-cycle Boolean repeats like a Boolean.
    const auto c = sequence(*p->expr);
    const bool boolean = !c.has_empty && !c.unbounded && c.terms == 1 &&
                         c.matches == 1 && c.span == 1;
    return check(repeat(p->repetition, c, boolean));
  }
  if(auto *d = n.as_if<DelayedSequenceExprSyntax>())
    return delayed(*d);
  if(auto *b = n.as_if<BinarySequenceExprSyntax>())
    return binary(*b);
  if(auto *f = n.as_if<FirstMatchSequenceExprSyntax>())
  {
    auto c = sequence(*f->expr);
    if(c.has_empty)
      fail("empty sequence in first_match");
    return c;
  }
  if(auto *c = n.as_if<ClockingSequenceExprSyntax>())
    return sequence(*c->expr);
  return sequence_costt::boolean();
}

bool sequence_screent::boolean_property(const SyntaxNode &n) const
{
  auto *p = n.as_if<SimplePropertyExprSyntax>();
  auto *s = p ? p->expr->as_if<SimpleSequenceExprSyntax>() : nullptr;
  return s && !s->repetition &&
         !bodies.count(unparenthesized(*s->expr).sourceRange().start());
}

sequence_screent::costt
sequence_screent::cases(const CasePropertyExprSyntax &cases)
{
  // Each arm costs at least one term (check_sequence).
  sequence_costt total{0, 0, 0};
  for(auto *item : cases.items)
  {
    const PropertyExprSyntax *arm = nullptr;
    if(auto *i = item->as_if<StandardPropertyCaseItemSyntax>())
      arm = i->expr;
    else if(auto *i = item->as_if<DefaultPropertyCaseItemSyntax>())
      arm = i->expr;
    if(!arm)
      continue;
    auto a = walk(*arm);
    a.terms = std::max<std::size_t>(1, a.terms);
    if(!a.operand)
      a.matches = 1;
    total.add(a, true);
  }
  return check(total);
}

// Properties combine their sequence and property operands as the first
// pass does: terms add up, matches multiply (add up for or and case). A
// plain Boolean lowers to a bool there and is not counted, except where a
// sequence is required (an implication's antecedent).
sequence_screent::costt sequence_screent::walk(const SyntaxNode &n)
{
  if(n.as_if<TimingControlSyntax>() || n.as_if<EventExpressionSyntax>())
    return {};
  if(n.as_if<SequenceExprSyntax>())
    return sequence(n);
  if(boolean_property(n))
    return {};
  if(auto *c = n.as_if<CasePropertyExprSyntax>())
    return cases(*c);
  const bool choice = n.kind == SyntaxKind::OrPropertyExpr;
  costt total;
  total.matches = choice ? 0 : 1;
  const auto add = [&](const costt &c)
  {
    if(!c.operand)
      return;
    total.operand = true;
    total.add(c, choice);
    if(total.matches > expansion_limit && !choice)
      excessive();
  };
  auto *b = n.as_if<BinaryPropertyExprSyntax>();
  if(
    b && (n.kind == SyntaxKind::ImplicationPropertyExpr ||
          n.kind == SyntaxKind::FollowedByPropertyExpr))
  {
    auto *left = b->left->as_if<SimplePropertyExprSyntax>();
    add(left ? sequence(*left->expr) : walk(*b->left));
    add(walk(*b->right));
  }
  else
    for(uint32_t i = 0; i < n.getChildCount(); ++i)
      if(auto *child = n.childNode(i))
        add(walk(*child));
  return total.operand ? check(total) : total;
}

// Why the native rewriter cannot take the property, or null.
const char *sequence_hazard(const SyntaxNode &root, const bodiest &bodies)
{
  return sequence_screent{bodies}.hazard(root);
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

const SimpleAssertionExpr *
state_predicate(const AssertionExpr &body, const declaration_scratcht *design)
{
  auto *s = body.as_if<SimpleAssertionExpr>();
  if(!s || s->repetition)
    return nullptr;
  bool pure = true;
  s->expr.visit(makeVisitor(
    [&](auto &visitor, const CallExpression &call)
    {
      pure &= design && design->pure_call(call);
      visitor.visitDefault(call);
    },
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

namespace
{
// The expansion of a temporal property. A negated timed implication is
// rewritten as followed-by. Iff uses each arm in both polarities, while not
// and an implies antecedent invert it. Track both term expansion and
// path-summed delay depth so deep nesting stays classified as unsafe while
// shallow expansion/compound-sequence cost guards can be distinguished on
// retry.
class temporal_expansiont
{
public:
  explicit temporal_expansiont(bool retry) : retry(retry)
  {
  }

  temporal_hazardt hazard(const AssertionExpr &property, bool cover)
  {
    visit(property, cover, false);
    // Sequence matching on a finite prefix does not wrap at a lasso edge.
    if(followed_by && unbounded)
      unsafe("unbounded followed-by property");
    // The sequence rewriter has its own budget. Decline a temporal
    // expansion that could replicate an independently expanding sequence.
    if(expands && compound_sequence)
      record(
        temporal_hazard_kindt::cost,
        "temporal expansion with compound sequence");
    return result;
  }

private:
  struct costt
  {
    size_t terms = 1;
    size_t depth = 0;

    // Another operand at the same tick.
    void add(const costt &c)
    {
      terms = saturated_sum(terms, c.terms);
      depth = std::max(depth, c.depth);
    }
  };

  const bool retry;
  temporal_hazardt result;
  bool followed_by = false, unbounded = false;
  bool expands = false, compound_sequence = false;

  void record(temporal_hazard_kindt kind, const char *why)
  {
    if(kind > result.kind)
      result = {kind, why};
  }
  void unsafe(const char *why)
  {
    record(temporal_hazard_kindt::unsafe, why);
  }

  size_t repeat_depth(size_t operand, const SequenceRepetition &);
  // `neg`: under a negation. `both`: in both polarities, under an iff.
  costt visit(const AssertionExpr &, bool neg, bool both);
  costt expand(const AssertionExpr &, bool neg, bool both);
  costt unary(const UnaryAssertionExpr &, bool neg, bool both);
  costt binary(const BinaryAssertionExpr &, bool neg, bool both);
  costt concatenation(const SequenceConcatExpr &, bool neg, bool both);
};

size_t
temporal_expansiont::repeat_depth(size_t operand, const SequenceRepetition &rep)
{
  // Nonconsecutive/goto and unbounded repetitions do not build a finite
  // chain of next operators in SVA_to_LTL (and sequence_hazard screens
  // their bounds independently).
  if(rep.kind != SequenceRepetition::Consecutive || !rep.range.max)
  {
    unbounded = true;
    return operand;
  }
  if(*rep.range.max == 0)
    return 0;
  return saturated_sum(
    operand, saturated_product(*rep.range.max - 1, saturated_sum(operand, 1)));
}

temporal_expansiont::costt
temporal_expansiont::unary(const UnaryAssertionExpr &u, bool neg, bool both)
{
  unbounded |= !u.range && (u.op == U::Always || u.op == U::SEventually);
  auto c = visit(u.expr, neg != (u.op == U::Not), both);
  if(u.range)
  {
    const auto *syntax = written_operator<UnarySelectPropertyExprSyntax>(u);
    const size_t lo = u.range->min;
    if(
      !syntax || !syntax->selector ||
      (!safe_selector(*syntax->selector) &&
       !parameterized_assertion(*syntax)) ||
      !u.range->max || lo > *u.range->max || *u.range->max > expansion_limit)
    {
      unsafe("unsafe temporal bound");
      return {0, 0};
    }
    expands = true;
    c.terms = interval_cost(c.terms, lo, *u.range->max);
    c.depth = saturated_sum(c.depth, *u.range->max);
  }
  else if(u.op == U::NextTime || u.op == U::SNextTime)
  {
    ++c.terms;
    c.depth = saturated_sum(c.depth, 1);
  }
  return c;
}

temporal_expansiont::costt
temporal_expansiont::binary(const BinaryAssertionExpr &b, bool neg, bool both)
{
  const bool same_tick =
    b.op == B::OverlappedImplication || b.op == B::OverlappedFollowedBy;
  const bool next_tick =
    b.op == B::NonOverlappedImplication || b.op == B::NonOverlappedFollowedBy;
  if(b.op == B::OverlappedFollowedBy || b.op == B::NonOverlappedFollowedBy)
  {
    followed_by = true;
    if(retry || !followed_by_sequence(b.left))
      unsafe("followed-by");
  }
  else if((same_tick || next_tick) && (neg || both) && !is_state(b.left))
    unsafe("negated timed implication");
  unbounded |= b.op == B::Until || b.op == B::SUntil || b.op == B::UntilWith ||
               b.op == B::SUntilWith;
  const bool iff = both || b.op == B::Iff;
  auto c = visit(b.left, neg != (b.op == B::Implies), iff);
  const auto left_depth = c.depth;
  const auto right = visit(b.right, neg, iff);
  c.add(right);
  if(same_tick || next_tick)
    c.depth = saturated_sum(left_depth, right.depth + next_tick);
  if(b.op == B::Iff)
  {
    expands = true;
    c.terms = saturated_product(c.terms, 2);
  }
  return c;
}

temporal_expansiont::costt temporal_expansiont::concatenation(
  const SequenceConcatExpr &concat,
  bool neg,
  bool both)
{
  // A concatenation of fixed delays and state predicates has at most one
  // match point and linear cost; count its elements without marking it an
  // independently expanding sequence. Sum maximum delay and element span
  // along both fixed and compound concatenations.
  bool fixed = !concat.elements.empty();
  size_t span = 0;
  for(const auto &e : concat.elements)
  {
    if(!e.delay.max || e.delay.min != *e.delay.max || !is_state(*e.sequence))
      fixed = false;
    const auto elem = visit(*e.sequence, neg, both);
    const size_t delay = e.delay.max ? *e.delay.max : e.delay.min;
    span = saturated_sum(span, saturated_sum(delay, elem.depth));
  }
  if(!fixed)
    compound_sequence = true;
  return {fixed ? concat.elements.size() : 1, span};
}

temporal_expansiont::costt
temporal_expansiont::expand(const AssertionExpr &expr, bool neg, bool both)
{
  if(auto *s = expr.as_if<SimpleAssertionExpr>())
  {
    compound_sequence |= s->repetition.has_value();
    costt c;
    if(auto *call = s->expr.as_if<AssertionInstanceExpression>())
    {
      if(call->isRecursiveProperty)
        c.depth = expansion_limit + 1;
      else
        c = visit(call->body, neg, both);
    }
    if(s->repetition)
      c.depth = repeat_depth(c.depth, *s->repetition);
    return c;
  }
  if(auto *u = expr.as_if<UnaryAssertionExpr>())
    return unary(*u, neg, both);
  if(auto *b = expr.as_if<BinaryAssertionExpr>())
    return binary(*b, neg, both);
  if(auto *cond = expr.as_if<ConditionalAssertionExpr>())
  {
    auto c = visit(cond->ifExpr, neg, both);
    if(cond->elseExpr)
      c.add(visit(*cond->elseExpr, neg, both));
    return c;
  }
  if(auto *cases = expr.as_if<CaseAssertionExpr>())
  {
    costt c{case_cost, 0};
    for(auto &item : cases->items)
      c.add(visit(*item.body, neg, both));
    if(cases->defaultCase)
      c.add(visit(*cases->defaultCase, neg, both));
    return c;
  }
  if(auto *ab = expr.as_if<AbortAssertionExpr>())
  {
    if(!retry && !safe_disable(ab->expr, true))
      unsafe("variable completion under assertion abort");
    return visit(ab->expr, neg, both);
  }
  if(auto *clk = expr.as_if<ClockingAssertionExpr>())
    return visit(clk->expr, neg, both);
  if(auto *d = expr.as_if<DisableIffAssertionExpr>())
  {
    if(!retry && !safe_disable(d->expr))
      unsafe("variable completion under disable iff");
    return visit(d->expr, neg, both);
  }
  if(auto *concat = expr.as_if<SequenceConcatExpr>())
    return concatenation(*concat, neg, both);
  compound_sequence = true;
  if(auto *match = expr.as_if<SequenceWithMatchExpr>())
  {
    auto c = visit(match->expr, neg, both);
    if(match->repetition)
      c.depth = repeat_depth(c.depth, *match->repetition);
    return c;
  }
  if(auto *first = expr.as_if<FirstMatchAssertionExpr>())
    return visit(first->seq, neg, both);
  if(auto *sw = expr.as_if<StrongWeakAssertionExpr>())
    return visit(sw->expr, neg, both);
  return {1, expansion_limit + 1};
}

temporal_expansiont::costt
temporal_expansiont::visit(const AssertionExpr &expr, bool neg, bool both)
{
  if(result.kind == temporal_hazard_kindt::unsafe)
    return {0, 0};
  const auto c = expand(expr, neg, both);
  if(c.depth > expansion_limit)
  {
    unsafe("temporal nesting deeper than 4096 cycles");
    return {0, 0};
  }
  if(c.terms > expansion_limit)
  {
    record(
      temporal_hazard_kindt::cost, "temporal expansion exceeds 4096 terms");
    return {expansion_limit + 1, c.depth};
  }
  return c;
}
} // namespace

temporal_hazardt
temporal_hazard(const AssertionExpr &a, bool disabled, bool cover, bool retry)
{
  if(
    disabled && !retry &&
    !(cover ? followed_by_sequence(a) && !is_property(a) : safe_disable(a)))
    return {
      temporal_hazard_kindt::unsafe, "variable completion under disable iff"};
  return temporal_expansiont{retry}.hazard(a, cover);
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
      [&](auto &visitor, const CallExpression &call)
      {
        // The operand, which may be a $past, is read at the same frame.
        const auto function = system_function(call.getSubroutineName());
        if(
          function == system_functiont::signedness_cast ||
          function == system_functiont::bit_vector)
          return visitor.visitDefault(call);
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
      end =
        walk(*e.sequence, (&e == c->elements.data() ? o : end) + e.delay.min);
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
    const bool now =
      b->op == B::OverlappedImplication || b->op == B::OverlappedFollowedBy;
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

namespace
{
// The latch of a clock gate, `always_latch if(!clk) en = value;`
struct enable_latcht
{
  const ProceduralBlockSymbol *process;
  const ValueExpressionBase *clock;
  const AssignmentExpression *store;
};

std::optional<enable_latcht> enable_latch(const ProceduralBlockSymbol &p)
{
  if(p.procedureKind != ProceduralBlockKind::AlwaysLatch)
    return {};
  const auto inside = [](const Statement *s)
  {
    while(const auto *block = s->as_if<BlockStatement>())
      s = &block->body;
    return s;
  };
  const auto *test = inside(&p.getBody())->as_if<ConditionalStatement>();
  if(
    !test || test->ifFalse || test->conditions.size() != 1 ||
    test->conditions[0].pattern || test->check != UniquePriorityCheck::None ||
    !reset_test(*test->conditions[0].expr, false))
    return {};
  const auto *s = inside(&test->ifTrue)->as_if<ExpressionStatement>();
  const auto *a = s ? s->expr.as_if<AssignmentExpression>() : nullptr;
  const auto *target = a ? scalar_clock_signal(&a->left()) : nullptr;
  if(
    !target || a->op || a->timingControl || target->getInitializer() ||
    has_effect(a->right(), false))
    return {};
  const ValueExpressionBase *clock = nullptr;
  test->conditions[0].expr->visit(makeVisitor(
    [&](auto &, const ValueExpressionBase &e) { clock = &e; }));
  bool feedback = !scalar_clock_signal(clock);
  a->right().visit(makeVisitor(
    [&](auto &, const ValueExpressionBase &e)
    { feedback |= &e.symbol == target; }));
  if(feedback)
    return {};
  return enable_latcht{&p, clock, a};
}
} // namespace

// Audit every timing control and clocking event across the elaborated design.
// The cycle model ticks every process in every frame, so an edge that cannot
// be traced to a top-level scalar input sets `unresolved`, never "no clock".
// `unrecognized` is the stricter allow-list of the four-state cycle model.
clock_auditt audit_clock_domains(Compilation &compilation)
{
  // The only driver of a signal: another scalar signal, or an expression.
  // Both are null for any other driver, or more than one.
  struct linkt
  {
    const Symbol *source = nullptr;
    bool port = false;
    const Expression *value = nullptr;
  };
  std::set<const Symbol *> roots;
  std::map<const Symbol *, linkt> links;
  std::map<const Symbol *, enable_latcht> latches;
  // The output port that alone drives a vector, or null
  std::map<const Symbol *, const Symbol *> words;
  // References that only connect or drive a signal do not observe it.
  std::set<const Expression *> connections;
  const auto link = [&](const Symbol *to, const Expression *value, bool input)
  {
    const auto *ref = value ? &value->unwrapImplicitConversions() : nullptr;
    connections.insert(ref);
    const linkt from{
      scalar_clock_signal(ref),
      input && ref && ref->kind == ExpressionKind::NamedValue,
      value};
    if(auto [it, fresh] = links.emplace(to, from); !fresh)
      it->second = {};
  };
  const auto drive = [&](const Expression &target, const Expression *value)
  {
    connections.insert(&target);
    if(const auto *signal = scalar_clock_signal(&target))
      return link(signal, value, false);
    target.visit(makeVisitor(
      [&](auto &, const ValueExpressionBase &e)
      {
        links[&e.symbol] = {};
        words[&e.symbol] = {};
      }));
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
          {
            const auto *word = actual->as_if<NamedValueExpression>();
            const bool whole =
              word && port->direction == ArgumentDirection::Out && signal &&
              signal->as_if<ValueSymbol>() &&
              word->type->isMatching(port->getType()) &&
              !words.contains(&word->symbol);
            drive(*actual, nullptr);
            if(whole)
              words[&word->symbol] = signal;
          }
        }
        else if(scalar)
          link(signal, actual, true);
      }
      v.visitDefault(instance);
    },
    [&](auto &, const ProceduralBlockSymbol &p)
    {
      if(const auto latch = enable_latch(p))
        latches.emplace(latch->store->left().getSymbolReference(), *latch);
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

  // The end of a chain of scalar connections, or null for a loop
  const auto terminal = [&](const Symbol *signal) -> const Symbol *
  {
    for(std::set<const Symbol *> seen; seen.insert(signal).second;)
    {
      const auto it = links.find(signal);
      if(it == links.end() || !it->second.source)
        return signal;
      signal = it->second.source;
    }
    return nullptr;
  };

  // A gate `en & clk`, where a latch that is open while `clk` is low drives
  // `en`, so that the output rises only together with `clk`.
  struct gatet
  {
    const ValueExpressionBase *clock = nullptr;
    const enable_latcht *latch = nullptr;
  };
  const auto clock_gate = [&](const linkt &driver) -> std::optional<gatet>
  {
    const auto *value =
      driver.value && !latches.empty()
        ? driver.value->unwrapImplicitConversions().as_if<BinaryExpression>()
        : nullptr;
    if(
      !value || (value->op != BinaryOperator::BinaryAnd &&
                 value->op != BinaryOperator::LogicalAnd))
      return {};
    const auto *left = &value->left().unwrapImplicitConversions(),
               *right = &value->right().unwrapImplicitConversions();
    for(const auto &[enable, clock] :
        {std::pair{left, right}, std::pair{right, left}})
    {
      const auto *en = scalar_clock_signal(enable);
      const auto *clk = scalar_clock_signal(clock);
      if(!en || !clk)
        continue;
      const auto latch = latches.find(terminal(en));
      const auto *source = terminal(clk);
      if(
        latch != latches.end() && !links.contains(latch->first) && source &&
        source == terminal(latch->second.clock->getSymbolReference()))
        return gatet{&clock->as<ValueExpressionBase>(), &latch->second};
    }
    return {};
  };

  // Follow single drivers and clock gates to a top-level input that has no
  // driver itself.
  struct origint
  {
    const Symbol *root = nullptr;
    bool ports = false; // Every step is an input port connection.
    bool gated = false;
  };
  const auto resolve = [&](const Symbol *signal) -> origint
  {
    origint result{nullptr, true};
    for(std::set<const Symbol *> seen; signal && seen.insert(signal).second;)
    {
      const auto it = links.find(signal);
      if(it == links.end())
      {
        result.root = roots.count(signal) ? signal : nullptr;
        return result;
      }
      if(roots.count(signal))
        break;
      result.ports &= it->second.port;
      signal = it->second.source;
      if(const auto gate = signal ? std::nullopt : clock_gate(it->second))
      {
        result.gated = true;
        signal = &gate->clock->symbol;
      }
    }
    return {};
  };

  // The gates of each clock. Only the gate itself may read the clock.
  std::map<const Symbol *, clock_gatest> gates;
  std::vector<const ValueExpressionBase *> gate_reads;
  if(!latches.empty())
    for(const auto &[signal, driver] : links)
    {
      const auto origin = resolve(signal);
      if(!origin.root || !origin.gated)
        continue;
      auto &group = gates[origin.root];
      group.clocks.insert(signal);
      const auto gate =
        driver.source ? std::nullopt : clock_gate(driver);
      if(!gate)
        continue;
      if(!resolve(&gate->clock->symbol).gated)
        group.operands.insert(gate->clock);
      group.latches.emplace(gate->latch->process, gate->latch->store);
      for(const auto *e : {gate->clock, gate->latch->clock})
      {
        connections.insert(e);
        gate_reads.push_back(e);
      }
    }

  // The scalar top-level inputs and the register bits that compute a signal
  // through single drivers
  struct conet
  {
    std::set<const Symbol *> inputs;
    std::vector<const Symbol *> registers;
  };
  std::set<const Symbol *> pending_cone;
  const auto cone_of =
    [&](auto &&self, const Symbol *signal, conet &cone) -> bool
  {
    const auto it = links.find(signal);
    if(it == links.end())
    {
      if(roots.count(signal))
        cone.inputs.insert(signal);
      else
        cone.registers.push_back(signal);
      return true;
    }
    if(roots.count(signal) || !pending_cone.insert(signal).second)
      return false;
    const ScopeGuard leave([&] { pending_cone.erase(signal); });
    if(it->second.source)
      return self(self, it->second.source, cone);
    const auto *driver = it->second.value;
    if(!driver || has_effect(*driver, false))
      return false;
    bool ok = true;
    driver->visit(makeVisitor(
      [&](auto &v, const ElementSelectExpression &e)
      {
        // One bit of a register behind the output port of a flop cell
        const auto *word = e.value().as_if<NamedValueExpression>();
        const auto port = word ? words.find(&word->symbol) : words.end();
        if(!e.type->isScalar() || port == words.end() || !port->second ||
           !e.selector().unwrapImplicitConversions().as_if<IntegerLiteral>())
          return v.visitDefault(e);
        cone.registers.push_back(port->second);
      },
      [&](auto &, const ValueExpressionBase &e)
      {
        ok = ok && (e.symbol.kind == SymbolKind::Parameter ||
                    (scalar_clock_signal(&e) && self(self, &e.symbol, cone)));
      },
      [&](auto &, const CallExpression &) { ok = false; }));
    return ok;
  };

  // The always_ff process of a register on a posedge. Slang rejects any other
  // driver, except initial blocks.
  const auto register_process =
    [&](const Symbol &signal) -> const TimedStatement *
  {
    for(const auto &p :
        signal.getParentScope()->membersOfType<ProceduralBlockSymbol>())
    {
      const auto *timed = p.procedureKind == ProceduralBlockKind::AlwaysFF
                            ? p.getBody().as_if<TimedStatement>()
                            : nullptr;
      if(!timed || (!process_edge(timed->timing) && !async_reset(*timed)))
        continue;
      bool writes = false, blocking = false;
      timed->stmt.visit(makeVisitor(
        [&](auto &, const AssignmentExpression &a)
        {
          if(a.left().getSymbolReference() != &signal)
            return;
          writes = true;
          blocking |= !a.isNonBlocking();
        }));
      if(writes)
        return blocking ? nullptr : timed;
    }
    return nullptr;
  };

  // Whether an asynchronous reset changes only at the times that the cycle
  // model has: together with top-level inputs other than `clock`, or once
  // after a clock edge, with a single register bit. No input may reset that
  // register, too, since both changes together could cause a glitch.
  const auto cycle_reset = [&](const Symbol *signal, const Symbol *clock)
  {
    conet cone;
    if(
      !cone_of(cone_of, signal, cone) || cone.inputs.contains(clock) ||
      cone.registers.size() > 1)
      return false;
    if(cone.registers.empty())
      return true;
    const auto *timed = register_process(*cone.registers.front());
    if(!timed)
      return false;
    conet resets;
    if(const auto reset = async_reset(*timed))
      for(const auto *r : reset->resets)
        if(!cone_of(cone_of, r, resets))
          return false;
    return resets.registers.empty() && !resets.inputs.contains(clock) &&
           std::none_of(
             resets.inputs.begin(),
             resets.inputs.end(),
             [&](const Symbol *s) { return cone.inputs.contains(s); });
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
    const auto [root, ports, gated] = resolve(sig);
    if(!root || (gated && edge != EdgeKind::PosEdge))
      return mark_unresolved(
        at,
        sig ? "derived clock " + sig->getHierarchicalPath()
            : "derived clock expression");
    if(edge != EdgeKind::PosEdge || !ports)
      mark_unrecognized(at);
    if(!ports)
      result.aliases.emplace(sig, root);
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
    [&](auto &v, const ProceduralBlockSymbol &p)
    {
      if(!display_process(p))
        v.visitDefault(p);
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
        if(const auto [root, ports, gated] = resolve(signal);
           !root || !ports || root == resolve(reset->clock).root)
        {
          mark_unrecognized(at);
          if(cycle_reset(signal, resolve(reset->clock).root))
            result.resets.insert(signal);
          else
            mark_unresolved(
              at,
              "derived asynchronous reset " + signal->getHierarchicalPath());
        }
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
      else if(
        const auto *sub = std::get<const SubroutineSymbol *>(call.subroutine))
        if(visited_subs.insert(sub).second)
          sub->visit(v);
      v.visitDefault(call);
    });
  for(const auto *top : compilation.getRoot().topInstances)
    top->visit(audit_visitor);

  // A cycle has no level of its own clock: the value before the edge, seen
  // by a sampled property, differs from the value after it.
  if(result.domain() == clock_auditt::domaint::single && !result.clocks.empty())
  {
    const auto &clock = result.clocks.front();
    if(clock.edge == EdgeKind::PosEdge)
      result.gates = std::move(gates[clock.symbol]);
    else
      for(const auto *e : gate_reads)
        reads.emplace_back(&e->symbol, e->sourceRange.start());
    for(const auto &[signal, at] : reads)
      if(resolve(signal).root == clock.symbol)
      {
        mark_unresolved(
          at, "clock " + signal->getHierarchicalPath() + " read as data");
        break;
      }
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
      if(
        auto *stmt = s.syntax
                       ? s.syntax->as_if<ConcurrentAssertionStatementSyntax>()
                       : nullptr)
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
        terms = saturated_sum(terms, self(self, *child));
      }
    auto k = item.kind;
    if(auto *id = item.as_if<syntax::IdentifierNameSyntax>())
      unverified |= declarations.count(id->identifier.valueText()) != 0;
    if(auto *u = item.as_if<syntax::UnarySelectPropertyExprSyntax>())
    {
      expands = true;
      if(!u->selector || !safe_selector(*u->selector))
        return expansion_limit + 1;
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
  return cost > expansion_limit || unverified ||
             (neg && implication && timed) || (expands && timed)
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
