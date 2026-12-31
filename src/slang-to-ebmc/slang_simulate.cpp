#include "slang_simulate.h"
#include "slang_clock.h"

#include <slang/ast/ASTVisitor.h>
#include <slang/ast/Compilation.h>
#include <slang/ast/EvalContext.h>
#include <slang/ast/symbols/AttributeSymbol.h>
#include <slang/diagnostics/DeclarationsDiags.h>
#include <slang/diagnostics/ExpressionsDiags.h>
#include <slang/diagnostics/ParserDiags.h>
#include <slang/driver/Driver.h>
#include <slang/parsing/LexerFacts.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <slang/syntax/SyntaxRewriter.h>
#include <slang/syntax/SyntaxTree.h>

#include <cctype>
#include <fstream>
#include <map>
#include <set>

namespace crisp::check {
namespace {
using namespace slang;
using namespace slang::ast;
using namespace slang::syntax;
using std::string;
using std::to_string;

bool sv_keyword(std::string_view name) {
    return parsing::LexerFacts::getKeywordTable(parsing::KeywordVersion::v1800_2023)->contains(name);
}

struct Strip : SyntaxRewriter<Strip> {
    // A generate arm can contain a single required member.
    void handle(const ConcurrentAssertionMemberSyntax& n) { emptyMember(n); }
    void handle(const ImmediateAssertionMemberSyntax& n) { emptyMember(n); }
    void emptyMember(const MemberSyntax& n) {
        replace(n, factory.emptyMember({}, {}, makeToken(parsing::TokenKind::Semicolon, ";")));
    }
    void handle(const PropertyDeclarationSyntax& n) { remove(n); }
    void handle(const SequenceDeclarationSyntax& n) { remove(n); }
    void handle(const DefaultDisableDeclarationSyntax& n) { remove(n); }
    void handle(const ConcurrentAssertionStatementSyntax& n) { empty(n); }
    void handle(const ImmediateAssertionStatementSyntax& n) { empty(n); }
    void empty(const StatementSyntax& n) {
        replace(n, factory.emptyStatement(nullptr, {}, makeToken(parsing::TokenKind::Semicolon, ";")));
    }
};

void leaves(SimPlan& plan, const Type& type, const string& path) {
    const auto& t = type.getCanonicalType();
    if (t.isStruct()) {
        for (const auto& field : t.as<Scope>().membersOfType<FieldSymbol>())
            leaves(plan, field.getType(), path + "." + string(field.name));
    } else if (t.isFixedSize() && (t.isUnpackedArray() ||
               (t.isPackedArray() && !t.getArrayElementType()->isScalar()))) {
        const auto range = t.getFixedRange();
        for (int64_t i = range.lower(); i <= range.upper(); ++i)
            leaves(plan, *t.getArrayElementType(), path + "[" + to_string(i) + "]");
    } else if (t.isIntegral()) {
        plan.inputs.push_back({path, t.getBitWidth()});
    } else throw std::runtime_error("unsupported simulation input " + path);
}

struct Design : ASTVisitor<Design> {
    std::map<const Symbol*, string> inputs;
    std::vector<const ProceduralBlockSymbol*> processes;
    std::set<string> edges;
    std::map<string, string> port_names;
    bool has_edge = false;

    // Follow direct input connections, including constant selections in bind ports.
    string input(const Expression& expr, EvalContext* context = nullptr) const {
        const auto& e = expr.unwrapImplicitConversions();
        if (auto* m = e.as_if<MemberAccessExpression>()) {
            auto base = input(m->value(), context);
            return base.empty() ? "" : base + "." + string(m->member.name);
        }
        if (auto* s = e.as_if<ElementSelectExpression>(); s && context) {
            auto base = input(s->value(), context);
            auto index = s->selector().eval(*context);
            if (base.empty() || !index.isInteger() || index.integer().hasUnknown()) return {};
            return base + "[" + index.integer().toString(LiteralBase::Decimal, false) + "]";
        }
        if (auto* s = e.as_if<RangeSelectExpression>(); s && context) {
            auto base = input(s->value(), context);
            auto left = s->left().eval(*context), right = s->right().eval(*context);
            if (base.empty() || !left.isInteger() || !right.isInteger() ||
                left.integer().hasUnknown() || right.integer().hasUnknown()) return {};
            auto kind = s->getSelectionKind();
            return base + "[" + left.integer().toString(LiteralBase::Decimal, false) +
                   (kind == RangeSelectionKind::Simple ? ":" : kind == RangeSelectionKind::IndexedUp ? "+:" : "-:") +
                   right.integer().toString(LiteralBase::Decimal, false) + "]";
        }
        auto* value = e.as_if<ValueExpressionBase>();
        if (value && inputs.contains(&value->symbol)) return inputs.at(&value->symbol);
        return {};
    }

    string edge(const TimingControl& timing) const {
        auto* e = timing.as_if<SignalEventControl>();
        if (!e || e->iffCondition) return {};
        if (e->edge == EdgeKind::None) {
            auto* ref = e->expr.getSymbolReference();
            if (ref && ref->kind == SymbolKind::ClockingBlock) return edge(ref->as<ClockingBlockSymbol>().getEvent());
        }
        auto id = input(e->expr);
        return e->edge == EdgeKind::PosEdge && port_names.contains(id) ? port_names.at(id) : "";
    }

    void handle(const GenerateBlockSymbol& block) {
        if (!block.isUninstantiated) visitDefault(block);
    }

    void handle(const InstanceSymbol& instance) {
        EvalContext context(instance);
        for (auto* port : instance.body.getPortList()) {
            auto* p = port->as_if<PortSymbol>();
            if (!p || p->direction != ArgumentDirection::In || !p->internalSymbol) continue;
            if (auto* binding = instance.getPortConnection(*p))
                if (auto* actual = binding->getExpression())
                    if (auto origin = input(*actual, &context); !origin.empty())
                        inputs.emplace(p->internalSymbol, origin);
        }
        visitDefault(instance);
    }

    void handle(const ProceduralBlockSymbol& p) {
        processes.push_back(&p);
        p.getBody().visit(makeVisitor([&](auto&, const SignalEventControl& e) {
            if (e.edge != EdgeKind::None) has_edge = true;
            if (auto name = edge(e); !name.empty()) edges.insert(name);
        }));
    }
    void handle(const ClockingBlockSymbol& b) {
        has_edge = true;
        if (auto name = edge(b.getEvent()); !name.empty()) edges.insert(name);
    }
};

const string dut = "$root.crisp_sim_tb.dut.";
const string monitor = dut + "crisp_shadow.";

struct Unsupported { string reason; };

string signal_path(const SimPlan& plan, const Symbol& symbol) {
    // Slang escapes punctuation in paths, but leaves keywords bare.
    auto path = symbol.getHierarchicalPath();
    if (!path.starts_with(plan.top + ".") ||
        (symbol.kind != SymbolKind::Variable && symbol.kind != SymbolKind::Net))
        throw Unsupported{"unprintable reference " + path};
    if (sv_keyword(symbol.name)) {
        path.insert(path.size() - symbol.name.size(), "\\");
        path += ' ';
    }
    return path.substr(plan.top.size() + 1);
}

// Register choices before following instance connections so bound assumptions
// can repair them through the same input mapping as ordinary ports.
void choices(driver::Driver& driver, Compilation& compilation, const InstanceSymbol& top,
             Design& design, SimPlan& plan) {
    std::unique_ptr<analysis::AnalysisManager> analysis;
    auto add = [&](const ValueSymbol& symbol) {
        std::string_view choice;
        for (auto* attr : compilation.getAttributes(symbol)) {
            if (attr->name != "anyseq" && attr->name != "anyconst") continue;
            if (!attr->getValue().isTrue()) continue;
            choice = attr->name;
            if (choice == "anyseq") break;
        }
        if (choice.empty() || symbol.getInitializer() || design.inputs.contains(&symbol)) return;
        if (!analysis) analysis = driver.runAnalysis(compilation);
        // Slang shares the driver list across equivalent instances.
        auto* scope = slang_to_ebmc::driver_scope(*symbol.getParentScope(), *analysis);
        auto* canonical = scope ? scope->find(symbol.name) : nullptr;
        if (!canonical || !canonical->as_if<ValueSymbol>() || !analysis->getDrivers(canonical->as<ValueSymbol>()).empty())
            return;
        auto id = (choice == "anyseq" ? "seq_" : "const_") + to_string(plan.choices.size());
        plan.choices.emplace(id, signal_path(plan, symbol));
        design.inputs.emplace(&symbol, id);
        leaves(plan, symbol.getType(), id);
    };
    top.body.visit(makeVisitor(
        [&](auto& visitor, const GenerateBlockSymbol& block) {
            if (!block.isUninstantiated) visitor.visitDefault(block);
        },
        [&](auto&, const NetSymbol& net) { add(net); },
        [&](auto&, const VariableSymbol& var) { add(var); }));
}

const AssertionExpr& expand(const AssertionExpr& a) {
    if (auto* s = a.as_if<SimpleAssertionExpr>(); s && !s->repetition) {
        if (auto* call = s->expr.as_if<AssertionInstanceExpression>()) {
            if (!call->localVars.empty() || call->isRecursiveProperty) throw Unsupported{"local variables or recursion"};
            return expand(call->body);
        }
    }
    return a;
}

const Expression& predicate(const AssertionExpr& a) {
    auto* s = a.as_if<SimpleAssertionExpr>();
    if (!s || s->repetition) throw Unsupported{"unsupported sequence or temporal operator"};
    return s->expr;
}

// Flip bit 63 of sign-extended values to order signed intervals as uint64_t,
// including ranges crossing zero. Undo the flip after sampling.
constexpr uint64_t sign_bit = uint64_t{1} << 63;
string draw(uint64_t lo, uint64_t hi, bool sign) {
    auto args = "64'd" + to_string(lo) + ",64'd" + to_string(hi);
    return sign ? "(pick(" + args + ", 1) ^ 64'h8000000000000000)" : "pick(" + args + ")";
}

// A constant can be repaired while choosing the first legal sample only.
string repair(const string& target, const string& value) {
    auto guard = target.starts_with("drive_const_") ? "if (" + monitor + "past_valid == 0) " : "";
    return guard + SimPlan::drive(target, value);
}

struct Bounds {
    uint64_t lo = 0, hi = UINT64_MAX;
    string predicate;
};
using Intervals = std::map<std::tuple<string, string, bool>, Bounds>;
using Guards = std::vector<std::pair<const Expression*, bool>>;

// Build each property separately so an unsupported subtree leaves no shadow logic.
struct PropertyBuilder {
    const Design& design;
    const SimPlan& plan;
    Intervals& intervals;
    EvalContext context;
    string prefix, registers, initials, updates, constraints, holds;
    std::map<string, string> history, cold;
    unsigned states = 0;
    bool immediate_edge = false;

    PropertyBuilder(const Design& d, const SimPlan& p, Intervals& ranges, const Symbol& scope, unsigned id)
        : design(d), plan(p), intervals(ranges), context(scope), prefix("p" + to_string(id) + "_") {}

    string save(const string& expr, unsigned width, bool sign = false) {
        if (!width) throw Unsupported{"non-integral history"};
        if (history.contains(expr)) return history.at(expr);
        auto name = prefix + to_string(history.size());
        registers += string("logic ") + (sign ? "signed " : "") + "[" + to_string(width - 1) +
                     ":0] " + name + " = '0;\n";
        updates += name + " <= " + expr + ";\n";
        return history[expr] = monitor + name;
    }

    string past(const Expression& arg, const string& current, unsigned depth) {
        if (design.input(arg, &context).starts_with("const_")) return current;
        auto prev = current;
        for (unsigned n = 0; n < depth; ++n)
            prev = save(prev, arg.type->getBitWidth(), arg.type->isSigned());
        // All missing samples share the same time-zero value and signed type.
        if (!cold.contains(current)) {
            auto name = prefix + "init" + to_string(cold.size());
            registers += "type(" + prev + ") " + name + ";\n";
            cold[current] = monitor + name;
            initials += cold[current] + " = " + current + ";\n";
        }
        return "(" + monitor + "past_valid >= " + to_string(depth) + " ? " + prev + " : " + cold.at(current) + ")";
    }

    string render(const Expression& source) {
        const auto& e = source.unwrapImplicitConversions();
        if (auto* v = e.as_if<ValueExpressionBase>(); v && v->symbol.kind != SymbolKind::Parameter &&
            v->symbol.kind != SymbolKind::EnumValue) {
            // An immediate check executes after the sampling clock rises.
            if (immediate_edge && design.input(e) == plan.signal(plan.clock)) return "1'b1";
            return dut + signal_path(plan, v->symbol);
        }
        if (auto value = e.eval(context); value.isInteger())
            return value.integer().toString(LiteralBase::Hex, true, UINT32_MAX);
        if (auto* m = e.as_if<MemberAccessExpression>()) return render(m->value()) + "." + string(m->member.name);
        if (auto* s = e.as_if<ElementSelectExpression>())
            return render(s->value()) + "[" + render(s->selector()) + "]";
        if (auto* s = e.as_if<RangeSelectExpression>()) {
            auto kind = s->getSelectionKind();
            return render(s->value()) + "[" + render(s->left()) +
                   (kind == RangeSelectionKind::Simple ? ":" : kind == RangeSelectionKind::IndexedUp ? "+:" : "-:") +
                   render(s->right()) + "]";
        }
        if (auto* u = e.as_if<UnaryExpression>(); u && !OpInfo::isLValue(u->op)) {
            // Slang 11 only provides OpInfo::getText for binary operators.
            using U = UnaryOperator;
            const char* op;
            switch (u->op) {
            case U::Plus: op = "+"; break;
            case U::Minus: op = "-"; break;
            case U::BitwiseNot: op = "~"; break;
            case U::BitwiseAnd: op = "&"; break;
            case U::BitwiseOr: op = "|"; break;
            case U::BitwiseXor: op = "^"; break;
            case U::BitwiseNand: op = "~&"; break;
            case U::BitwiseNor: op = "~|"; break;
            case U::BitwiseXnor: op = "~^"; break;
            case U::LogicalNot: op = "!"; break;
            default: throw Unsupported{"unprintable unary operator"};
            }
            return "(" + string(op) + "(" + render(u->operand()) + "))";
        }
        if (auto* b = e.as_if<BinaryExpression>())
            return "(" + render(b->left()) + " " + string(OpInfo::getText(b->op)) + " " + render(b->right()) + ")";
        if (auto* c = e.as_if<ConditionalExpression>(); c && c->conditions.size() == 1 && !c->conditions[0].pattern)
            return "(" + render(*c->conditions[0].expr) + " ? " + render(c->left()) + " : " + render(c->right()) + ")";
        if (auto* c = e.as_if<ConcatenationExpression>()) {
            string args;
            for (auto* arg : c->operands()) args += (args.empty() ? "" : ", ") + render(*arg);
            return "{" + args + "}";
        }
        if (auto* r = e.as_if<ReplicationExpression>())
            return "{" + render(r->count()) + render(r->concat()) + "}";
        if (auto* i = e.as_if<InsideExpression>()) {
            // Preserve the common comparison type Slang assigned to the entire list.
            auto operand = [&](const Expression& arg) {
                auto value = render(arg);
                auto& type = *arg.type;
                if (type.isSigned() != arg.unwrapImplicitConversions().type->isSigned())
                    value = string(type.isSigned() ? "$signed(" : "$unsigned(") + value + ")";
                return "(" + value + ")";
            };
            auto lhs = operand(i->left());
            string items;
            for (auto* item : i->rangeList()) {
                if (!items.empty()) items += " || ";
                if (auto* range = item->as_if<ValueRangeExpression>()) {
                    if (range->rangeKind != ValueRangeKind::Simple) throw Unsupported{"inside range"};
                    items += "(" + lhs + " >= " + operand(range->left()) + " && " +
                             lhs + " <= " + operand(range->right()) + ")";
                } else items += "(" + lhs + " == " + operand(*item) + ")";
            }
            return "(" + items + ")";
        }
        if (auto* c = e.as_if<CallExpression>()) {
            auto name = c->getSubroutineName();
            auto args = c->arguments();
            if (name == "$sampled" && args.size() == 1) return render(*args.front());
            if (name == "$past" || name == "$stable" || name == "$changed" || name == "$rose" || name == "$fell") {
                auto depth = name == "$past" && args.size() == 2 ? number(*args[1]).value_or(0) :
                             args.size() == 1 ? 1 : 0;
                if (!depth || depth > 256) throw Unsupported{"unsupported sampling depth or clock"};
                auto& a = *args.front();
                auto current = render(a);
                auto prev = past(a, current, depth);
                if (name == "$past") return prev;
                if (name == "$stable" || name == "$changed")
                    return "(" + current + (name == "$stable" ? " == " : " != ") + prev + ")";
                return "(1'(" + prev + ") == " + (name == "$rose" ? "0" : "1") +
                       " && 1'(" + current + ") != 1'(" + prev + "))";
            }
            if (args.size() == 1 && (name == "$onehot" || name == "$onehot0" || name == "$countones" ||
                                     name == "$signed" || name == "$unsigned" || name == "$isunknown"))
                return string(name) + "(" + render(*args.front()) + ")";
            throw Unsupported{"unsupported call " + string(name)};
        }
        if (auto* cast = e.as_if<ConversionExpression>(); cast && e.type->isIntegral() && cast->operand().type->isIntegral())
            return string(e.type->isSigned() ? "$signed(" : "$unsigned(") + to_string(e.type->getBitWidth()) +
                   "'(" + render(cast->operand()) + "))";
        throw Unsupported{"unprintable expression " + string(toString(e.kind))};
    }

    std::optional<uint64_t> number(const Expression& e) {
        auto value = e.eval(context);
        if (!value.isInteger()) return {};
        return value.integer().as<uint64_t>();
    }

    string target(const Expression& source) {
        const auto& e = source.unwrapImplicitConversions();
        if (auto* call = e.as_if<CallExpression>(); call &&
            (call->getSubroutineName() == "$signed" || call->getSubroutineName() == "$unsigned"))
            return target(*call->arguments().front());
        if (auto* cast = e.as_if<ConversionExpression>(); cast &&
            cast->operand().type->getBitWidth() == e.type->getBitWidth()) return target(cast->operand());
        auto port = design.input(e, &context);
        auto base = port.substr(0, port.find_first_of(".["));
        if (port.empty() || base == plan.signal(plan.clock) || base == plan.signal(plan.reset)) return {};
        return "drive_" + port;
    }

    void hold(const Expression& arg, const string& guard) {
        if (auto* concat = arg.as_if<ConcatenationExpression>()) {
            for (auto* operand : concat->operands()) hold(*operand, guard);
        } else if (auto name = target(arg); !name.empty()) {
            auto prev = past(arg, render(arg), 1);
            holds += "if (" + guard + ") " + repair(name, prev);
        }
    }

    // Repair violated predicates only. Overlapping constraints still have to
    // pass the full combinational check after all repairs settle.
    void hint(const Expression& source, const string& guard) {
        const auto& e = source.unwrapImplicitConversions();
        using B = BinaryOperator;
        if (auto* c = e.as_if<ConditionalExpression>()) {
            auto test = render(*c->conditions.front().expr);
            hint(c->left(), guard + " && " + test);
            hint(c->right(), guard + " && !(" + test + ")");
        }
        if (auto* c = e.as_if<CallExpression>(); c && c->getSubroutineName() == "$stable") {
            hold(*c->arguments().front(), guard);
            return;
        }
        auto* u = e.as_if<UnaryExpression>();
        bool negate = u && (u->op == UnaryOperator::LogicalNot || u->op == UnaryOperator::BitwiseNot);
        auto& bit = negate ? u->operand() : e;
        if (bit.type->getBitWidth() == 1) {
            if (auto name = target(bit); !name.empty()) {
                constraints += "if (" + guard + ") " + repair(name, negate ? "1'b0" : "1'b1");
                return;
            }
        }
        if (auto* b = e.as_if<BinaryExpression>()) {
            if (b->op == B::LogicalAnd) {
                hint(b->left(), guard);
                hint(b->right(), guard);
                return;
            }
            if (b->op == B::LogicalImplication) {
                hint(b->right(), guard + " && (" + render(b->left()) + ")");
                return;
            }
            auto name = target(b->left());
            bool reverse = name.empty();
            auto& lhs = reverse ? b->right() : b->left();
            auto& rhs = reverse ? b->left() : b->right();
            if (reverse) name = target(lhs);
            if (name.empty()) return;
            auto op = b->op;
            if (op == B::Equality) {
                auto* past = rhs.unwrapImplicitConversions().as_if<CallExpression>();
                if (past && past->getSubroutineName() == "$past") {
                    auto args = past->arguments();
                    if ((args.size() == 1 || (args.size() == 2 && number(*args[1]) == 1)) &&
                        target(*args.front()) == name) hold(*args.front(), guard);
                    return;
                }
            }
            auto bound = number(rhs);
            // Wide inputs tied to a register (e.g. a memory read port) cannot
            // be guessed reliably once the register has a random initial value.
            if (!bound && op == B::Equality && rhs.unwrapImplicitConversions().as_if<ValueExpressionBase>()) {
                constraints += "if (" + guard + " && !" + render(e) + ") " + repair(name, render(rhs));
                return;
            }
            auto width = lhs.unwrapImplicitConversions().type->getBitWidth();
            if (!bound || !width || width > 64) return;
            bool sign = lhs.type->isSigned();
            uint64_t lo = sign ? sign_bit - (uint64_t{1} << (width - 1)) : 0;
            uint64_t hi = lo + (UINT64_MAX >> (64 - width));
            auto value = *bound ^ (sign ? sign_bit : 0);
            if (value < lo || value > hi) return;
            if (reverse) {
                if (op == B::LessThan) op = B::GreaterThan;
                else if (op == B::LessThanEqual) op = B::GreaterThanEqual;
                else if (op == B::GreaterThan) op = B::LessThan;
                else if (op == B::GreaterThanEqual) op = B::LessThanEqual;
            }
            switch (op) {
            case B::LessThanEqual: hi = value; break;
            case B::LessThan:
                if (value == lo) return;
                hi = value - 1;
                break;
            case B::GreaterThanEqual: lo = value; break;
            case B::GreaterThan:
                if (value == hi) return;
                lo = value + 1;
                break;
            case B::Equality: lo = hi = value; break;
            case B::Inequality:
                if (value == lo) ++lo;
                else if (value == hi) --hi;
                else {
                    constraints += "if (" + guard + " && !" + render(e) + ") " +
                                   repair(name, "$urandom_range(1) ? " + draw(lo, value - 1, sign) +
                                                  " : " + draw(value + 1, hi, sign));
                    return;
                }
                break;
            default: return;
            }
            auto& bounds = intervals[{guard, name, sign}];
            bounds.lo = std::max(bounds.lo, lo);
            bounds.hi = std::min(bounds.hi, hi);
            if (!bounds.predicate.empty()) bounds.predicate += " && ";
            bounds.predicate += render(e);
        }
        if (auto* i = e.as_if<InsideExpression>()) {
            auto name = target(i->left());
            if (name.empty()) return;
            bool sign = i->left().type->isSigned();
            auto bias = sign ? sign_bit : 0;
            string cases;
            unsigned n = 0;
            for (auto* item : i->rangeList()) {
                auto* range = item->as_if<ValueRangeExpression>();
                auto lo = number(range ? range->left() : *item);
                auto hi = range ? number(range->right()) : lo;
                if (!lo || !hi) return;
                cases += to_string(n++) + ": " + repair(name, draw(*lo ^ bias, *hi ^ bias, sign));
            }
            constraints += "if (" + guard + " && !" + render(e) + ") case ($urandom_range(" +
                           to_string(n - 1) + "))\n" + cases + "endcase\n";
        }
    }

    struct Step {
        unsigned lo, hi;
        string condition; // Predicate at delay zero, otherwise a guard on every tick.
    };
    struct Sequence {
        std::vector<Step> steps;
        unsigned length = 0;

        void delay(const SequenceRange& range, const string& guard) {
            if (!range.max) throw Unsupported{"unbounded delay"};
            if (*range.max < range.min || *range.max > 256 - length)
                throw Unsupported{"expected an ordered delay range within 256 cycles"};
            length += *range.max;
            if (!*range.max) return;
            if (!steps.empty() && steps.back().hi && steps.back().condition == guard) {
                steps.back().lo += range.min;
                steps.back().hi += *range.max;
            } else steps.push_back({range.min, *range.max, guard});
        }
    };

    void sequence(Sequence& seq, const AssertionExpr& expr, const string& guard) {
        auto& a = expand(expr);
        if (auto* concat = a.as_if<SequenceConcatExpr>()) {
            for (auto& elem : concat->elements) {
                seq.delay(elem.delay, guard);
                sequence(seq, *elem.sequence, guard);
            }
        } else if (auto* b = a.as_if<BinaryAssertionExpr>(); b && b->op == BinaryAssertionOperator::Throughout) {
            auto test = render(predicate(expand(b->left)));
            seq.steps.push_back({0, 0, test});
            sequence(seq, b->right, guard + " && (" + test + ")");
        } else if (auto* s = a.as_if<SimpleAssertionExpr>(); s && s->repetition) {
            auto& r = *s->repetition;
            if (r.kind != SequenceRepetition::Consecutive || !r.range.min ||
                r.range.max != r.range.min || r.range.min > 256)
                throw Unsupported{"expected fixed consecutive repetition within 256 cycles"};
            auto test = render(s->expr);
            for (unsigned i = 0; i < r.range.min; ++i) {
                if (i) seq.delay({1, 1}, guard);
                seq.steps.push_back({0, 0, test});
            }
        } else if (auto* u = a.as_if<UnaryAssertionExpr>(); u && u->op == UnaryAssertionOperator::Not) {
            seq.steps.push_back({0, 0, "!(" + render(predicate(expand(u->expr))) + ")"});
        } else if (auto* b = a.as_if<BinaryAssertionExpr>()) {
            throw Unsupported{"unsupported sequence operator " + string(toString(b->op))};
        } else if (auto* u = a.as_if<UnaryAssertionExpr>()) {
            throw Unsupported{"unsupported property operator " + string(toString(u->op))};
        } else {
            seq.steps.push_back({0, 0, render(predicate(a))});
        }
    }

    // For an antecedent we can merge all matches ending on the same edge.
    // For a consequent, bit k tracks the start k clocks ago. An eligible
    // delay can both advance now and leave a continuation for a later tick.
    string match(const Sequence& seq, const string& start, unsigned width = 1, string* pending = nullptr) {
        auto current = to_string(width) + "'(" + start + ")";
        for (auto& step : seq.steps) {
            if (!step.hi) {
                current = "((" + step.condition + ") ? " + current + " : '0)";
                continue;
            }
            string window;
            for (unsigned age = 0; age < step.hi; ++age) {
                if (age >= step.lo) window += current + " | ";
                if (pending) *pending += " | " + current;
                auto prev = save(width > 1 ? current + " << 1" : current, width);
                current = "((" + step.condition + ") ? " + prev + " : '0)";
            }
            current = "(" + window + current + ")";
        }
        return current;
    }

    // A single response only needs a bit per age. A hit retires all
    // eligible starts, except for repetition which requires every sample.
    string deadline(string due, const string& enabled, const string& result,
                    unsigned lo, unsigned hi, bool repeat) {
        string window;
        for (unsigned age = 0; age < hi; ++age) {
            if (age >= lo) {
                if (repeat) window += "(" + due + ") || ";
                else due += " && !(" + result + ")";
            }
            due = enabled + " && " + save(due, 1);
        }
        return repeat ? "(" + window + due + ")" : due;
    }

    string state(unsigned width) {
        auto id = prefix + "live" + to_string(states++);
        registers += "bit [" + to_string(width - 1) + ":0] " + id + " = '0;\n";
        return id;
    }

    SimPlan::Check check(const AssertionExpr& expr, const string& name, const string& enabled, bool cover) {
        using B = BinaryAssertionOperator;
        std::vector<const AssertionExpr*> clauses;
        auto split = [&](auto&& self, const AssertionExpr& a) -> void {
            auto& body = expand(a);
            if (auto* b = body.as_if<BinaryAssertionExpr>(); b && b->op == B::And) {
                self(self, b->left);
                self(self, b->right);
            } else clauses.push_back(&body);
        };
        split(split, expr);

        string triggered = "1'b0", failed = "1'b0", satisfied = "'1";
        for (auto* body : clauses) {
            auto trigger = enabled;
            Sequence response;
            bool joint = cover && clauses.size() > 1;
            if (auto* b = body->as_if<BinaryAssertionExpr>(); b &&
                (b->op == B::OverlappedImplication || b->op == B::NonOverlappedImplication)) {
                Sequence antecedent;
                sequence(antecedent, b->left, enabled);
                if (joint && antecedent.length)
                    throw Unsupported{"cover conjunction with a delayed antecedent"};
                trigger = match(antecedent, enabled);
                if (b->op == B::NonOverlappedImplication) response.delay({1, 1}, enabled);
                body = &b->right;
            }
            sequence(response, *body, enabled);
            if (cover) {
                if (!joint) return {name, match(response, trigger), "0", true};
                // Join only successes from the same start. One conjunct
                // must have succeeded nonvacuously for a cover hit.
                auto carry = [&](const string& hits) {
                    auto id = state(257);
                    auto seen = "((" + enabled + ") ? (" + monitor + id + " | " + hits + ") : '0)";
                    updates += id + " <= " + seen + " << 1;\n";
                    return seen;
                };
                auto hit = carry(match(response, trigger, 257));
                auto vacuous = trigger == enabled ? "'0" : carry("257'(!(" + trigger + "))");
                triggered += " | " + hit;
                satisfied += " & (" + hit + " | " + vacuous + ")";
            } else if (!response.length || (response.steps.size() == 2 && response.steps[0].hi)) {
                auto& first = response.steps.front();
                auto test = response.length ? response.steps.back().condition : match(response, "1'b1");
                auto due = deadline(trigger, enabled, test, first.lo, first.hi, false);
                triggered += " || (" + trigger + ")";
                if (!plan.reset.empty() && response.length)
                    triggered += " || (" + match(response, trigger) + ") || (" + due + ")";
                failed += " || ((" + due + ") && !(" + test + "))";
            } else {
                auto width = response.length + 1;
                auto id = state(width);
                auto live = "(" + monitor + id + " | " + to_string(width) + "'(" + trigger + "))";
                string pending = "'0";
                auto hit = match(response, trigger, width, &pending);
                // Retire every hit. Fail on the first edge with no match
                // and no remaining continuation for this particular start.
                auto open = "(" + live + " & ~" + hit + ")";
                updates += id + " <= (" + enabled + ") ? ((" + open + " & (" + pending + ")) << 1) : '0;\n";
                triggered += " || |" + live;
                failed += " || |(" + open + " & ~(" + pending + "))";
            }
        }
        if (cover) return {name, "|((" + triggered + ") & (" + satisfied + "))", "0", true};
        return {name, enabled + " && (" + triggered + ")", enabled + " && (" + failed + ")", false};
    }

    void build(SimPlan& out, const Scope& scope, const string& name, AssertionKind kind,
               const AssertionExpr* body, const Expression* rhs, const TimingControl* timing,
               bool initial, const Guards& guards) {
        const Expression* disable = nullptr;
        if (body) {
            while (true) {
                body = &expand(*body);
                if (auto* clock = body->as_if<ClockingAssertionExpr>()) {
                    if (timing) throw Unsupported{"multiple clocks"};
                    timing = &clock->clocking;
                    body = &clock->expr;
                } else if (auto* d = body->as_if<DisableIffAssertionExpr>()) {
                    if (disable) throw Unsupported{"nested disable"};
                    disable = &d->condition;
                    body = &d->expr;
                } else break;
            }
            if (!timing)
                if (auto* b = scope.getCompilation().getDefaultClocking(scope))
                    timing = &b->as<ClockingBlockSymbol>().getEvent();
            if (!disable) disable = scope.getCompilation().getDefaultDisable(scope);
        }
        if (timing && timing->kind != TimingControlKind::ImplicitEvent &&
            (plan.clock.empty() || design.edge(*timing) != plan.clock))
            throw Unsupported{"different or unsupported clock"};
        immediate_edge = !body && timing && timing->kind == TimingControlKind::SignalEvent;
        auto enabled = disable ? "!(" + render(*disable) + ")" : "1'b1";
        auto trigger = enabled;
        if (initial) trigger += " && " + monitor + "past_valid == 0";
        for (auto [condition, invert] : guards)
            trigger += string(invert ? " && !(" : " && (") + render(*condition) + ")";
        if (kind != AssertionKind::Assume) {
            bool cover = kind != AssertionKind::Assert;
            if (body) out.checks.push_back(check(*body, name, enabled, cover));
            else {
                auto test = render(*rhs);
                out.checks.push_back({name, cover ? trigger + " && (" + test + ")" : trigger,
                                      "(" + trigger + ") && !(" + test + ")", cover});
            }
        } else {
            const Expression* lhs = nullptr;
            unsigned min_delay = 0, max_delay = 0;
            bool repeat = false;
            if (body) {
                if (auto* b = body->as_if<BinaryAssertionExpr>()) {
                    if (b->op == BinaryAssertionOperator::NonOverlappedImplication)
                        min_delay = max_delay = 1;
                    else if (b->op != BinaryAssertionOperator::OverlappedImplication)
                        throw Unsupported{"unsupported temporal operator"};
                    lhs = &predicate(b->left);
                    body = &b->right;
                }
                if (auto* seq = body->as_if<SequenceConcatExpr>()) {
                    if (seq->elements.size() != 1) throw Unsupported{"multi-element consequent"};
                    const auto& step = seq->elements.front();
                    if (!step.delay.max) throw Unsupported{"unbounded delay"};
                    if (*step.delay.max < step.delay.min || *step.delay.max > 256 - max_delay)
                        throw Unsupported{"expected an ordered delay range within 256 cycles"};
                    min_delay += step.delay.min;
                    max_delay += *step.delay.max;
                    body = step.sequence;
                }
                if (auto* s = body->as_if<SimpleAssertionExpr>(); s && s->repetition) {
                    const auto& r = *s->repetition;
                    if (r.kind != SequenceRepetition::Consecutive || !r.range.min || r.range.max != r.range.min ||
                        r.range.min > 256 || min_delay != max_delay || r.range.min - 1 > 256 - max_delay)
                        throw Unsupported{"expected fixed consecutive repetition within 256 cycles at a fixed delay"};
                    max_delay += r.range.min - 1;
                    repeat = true;
                    rhs = &s->expr;
                } else rhs = &predicate(*body);
            }
            if (lhs) trigger += " && (" + render(*lhs) + ")";
            auto result = render(*rhs);
            auto due = deadline(trigger, enabled, result, min_delay, max_delay, repeat);
            out.assume_ok += " && !((" + due + ") && !(" + result + "))";
            // A post-reset $stable can lock in the last reset draw. Try the
            // undelayed bounds there first, then retry with only active hints.
            auto* binary = rhs->as_if<BinaryExpression>();
            bool bound = rhs->as_if<InsideExpression>() || (binary && OpInfo::isComparison(binary->op));
            if (disable && !lhs && !max_delay && !initial && guards.empty() && bound)
                due = "(" + due + " || prime_holds)";
            hint(*rhs, due);
            out.constraints += constraints;
            out.holds += holds;
        }
        out.registers += registers;
        out.initials += initials;
        out.updates += updates;
    }
};

// An assignment or other procedural side effect can change a guard before
// a check executes. Only sample blocks made entirely of checks.
bool checks_only(const Statement& stmt) {
    if (auto* b = stmt.as_if<BlockStatement>())
        return b->blockKind == StatementBlockKind::Sequential && checks_only(b->body);
    if (auto* l = stmt.as_if<StatementList>()) {
        for (auto* s : l->list)
            if (!checks_only(*s)) return false;
        return true;
    }
    if (auto* c = stmt.as_if<ConditionalStatement>())
        return checks_only(c->ifTrue) && (!c->ifFalse || checks_only(*c->ifFalse));
    if (auto* i = stmt.as_if<ImmediateAssertionStatement>())
        return (!i->ifTrue || checks_only(*i->ifTrue)) && (!i->ifFalse || checks_only(*i->ifFalse));
    return stmt.as_if<ConcurrentAssertionStatement>() || stmt.as_if<EmptyStatement>();
}

void collect(const Design& design, SimPlan& plan) {
    Intervals intervals;
    unsigned id = 0;
    for (auto* process : design.processes) {
        const auto& scope = *process->getParentScope();
        const bool initial = process->procedureKind == ProceduralBlockKind::Initial;
        auto* clocked = process->getBody().as_if<TimedStatement>();
        const bool safe = checks_only(clocked ? clocked->stmt : process->getBody());
        Guards guards;
        auto walk = [&](auto&& self, const Statement& stmt, string label,
                        const TimingControl* timing, bool nested = false) -> void {
            if (auto* b = stmt.as_if<BlockStatement>()) {
                if (b->blockSymbol) label = b->blockSymbol->name;
                self(self, b->body, label, timing);
                return;
            }
            if (auto* l = stmt.as_if<StatementList>()) {
                for (auto* s : l->list) self(self, *s, "", timing);
                return;
            }
            if (auto* t = stmt.as_if<TimedStatement>()) {
                self(self, t->stmt, label, &t->timing);
                return;
            }
            if (auto* c = stmt.as_if<ConditionalStatement>(); c && clocked && c->conditions.size() == 1 &&
                !c->conditions.front().pattern && timing && timing->kind == TimingControlKind::SignalEvent) {
                guards.emplace_back(c->conditions.front().expr, false);
                self(self, c->ifTrue, "", timing);
                if (c->ifFalse) {
                    guards.back().second = true;
                    self(self, *c->ifFalse, "", timing);
                }
                guards.pop_back();
                return;
            }
            auto* a = stmt.as_if<ConcurrentAssertionStatement>();
            auto* i = stmt.as_if<ImmediateAssertionStatement>();
            if (!a && !i) {
                // Keep conditional or loop-scoped checks visible without silently
                // treating them as unconditional obligations.
                stmt.visit(makeVisitor(
                    [&](auto&, const ConcurrentAssertionStatement& nested) {
                        self(self, nested, "", nullptr, true);
                    },
                    [&](auto&, const ImmediateAssertionStatement& nested) {
                        self(self, nested, "", nullptr, true);
                    }));
                return;
            }
            auto kind = a ? a->assertionKind : i->assertionKind;
            if (kind == AssertionKind::Restrict) kind = AssertionKind::Assume;
            ++id;
            if (label.empty() && stmt.syntax && stmt.syntax->label)
                label = stmt.syntax->label->name.valueText();
            if (label.empty()) label = (kind == AssertionKind::Assume ? "assume." :
                                        kind == AssertionKind::Assert ? "assert." : "cover.") + to_string(id);
            auto name = scope.asSymbol().getHierarchicalPath() + "." + label;
            try {
                if ((initial && (kind != AssertionKind::Assume || timing)) || (i && i->isDeferred))
                    throw Unsupported{"initial or deferred assertion"};
                if (nested || ((i || kind == AssertionKind::Assume) ? !safe : !guards.empty()))
                    throw Unsupported{"procedural control flow"};
                if (i && kind != AssertionKind::Assume) {
                    auto proc = process->procedureKind;
                    bool comb = plan.clock.empty() && proc == ProceduralBlockKind::AlwaysComb;
                    bool edge = (proc == ProceduralBlockKind::Always || proc == ProceduralBlockKind::AlwaysFF) &&
                                clocked && timing && timing->kind == TimingControlKind::SignalEvent;
                    if (!comb && !edge)
                        throw Unsupported{"unsupported immediate assertion clock"};
                }
                PropertyBuilder(design, plan, intervals, scope.asSymbol(), id).build(
                    plan, scope, name, kind, a ? &a->propertySpec : nullptr, i ? &i->cond : nullptr, timing,
                    initial, guards);
            } catch (const Unsupported& error) {
                (kind == AssertionKind::Assume ? plan.skipped_assumes :
                 kind == AssertionKind::Assert ? plan.skipped_asserts : plan.skipped_covers)
                    .emplace_back(name, error.reason);
            }
        };
        walk(walk, process->getBody(), "", nullptr);
    }
    // Intersect bounds with the same guard, even across separate assumptions.
    for (auto& [key, bounds] : intervals) {
        auto& [guard, name, sign] = key;
        if (bounds.lo <= bounds.hi)
            plan.constraints += "if (" + guard + " && !(" + bounds.predicate + ")) " +
                                repair(name, draw(bounds.lo, bounds.hi, sign));
    }
}
} // namespace

SimPlan plan_simulation(const front::Task& task, const std::filesystem::path& rtl) {
    driver::Driver driver;
    driver.addStandardArgs();
    std::vector<string> args{"crisp", "--single-unit", "--color-diagnostics=false", "--std=1800-2023"};
    bool relaxed = task.rtl_mode.value == front::RtlMode::relaxed;
    if (relaxed) args.insert(args.end(), {"--allow-enum-literal-width-mismatch", "--allow-use-before-declare"});
    else args.emplace_back("-Werror");
    if (task.top) args.insert(args.end(), {"--top", task.top->value});
    for (auto& d : task.defines) args.push_back("-D" + d.value.name + (d.value.value ? "=" + *d.value.value : ""));
    for (auto& p : task.params) args.push_back("-G" + p.value.name + "=" + p.value.value);
    for (auto& dir : task.includes) args.push_back("-I" + dir.value.string());
    for (auto& file : task.files) args.push_back(file.value.string());
    std::vector<const char*> argv;
    for (auto& arg : args) argv.push_back(arg.c_str());
    if (!driver.parseCommandLine(argv.size(), argv.data()) || !driver.processOptions())
        throw std::runtime_error("invalid simulation options");
    driver.options.numThreads = 1;
    if (relaxed)
        for (auto code : {diag::DeclarationsAtStart, diag::RangeWidthOOB})
            driver.diagEngine.setBaselineSeverity(code, DiagnosticSeverity::Warning);
    driver.diagEngine.setBaselineSeverity(diag::AlwaysInChecker, DiagnosticSeverity::Ignored);
    if (!driver.parseAllSources()) throw std::runtime_error("cannot read simulation sources");
    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, true);
    if (!driver.reportDiagnostics(true)) throw std::runtime_error("simulation elaboration failed");
    auto tops = compilation->getRoot().topInstances;
    if (tops.size() != 1) throw std::runtime_error("simulation requires one top");
    auto& top = *tops.front();
    SimPlan plan;
    plan.top = top.name;
    Design design;
    std::set<string> bits, clocks;
    std::map<string, bool> resets;
    for (auto* port : top.body.getPortList()) {
        auto* p = port->as_if<PortSymbol>();
        if (!p || p->direction != ArgumentDirection::In) continue;
        string name(p->name);
        auto id = to_string(plan.ports.size());
        plan.ports.emplace(name, id);
        design.inputs.emplace(p->internalSymbol, id);
        if (p->getType().getBitWidth() == 1) {
            design.port_names.emplace(id, name);
            bits.insert(name);
            auto lower = name;
            for (char& c : lower) c = std::tolower(static_cast<unsigned char>(c));
            static const std::set<string> conventional{"clk", "clock", "aclk", "clk_i", "clock_i",
                                                       "aclk_i", "ap_clk", "clk_por"};
            if (conventional.contains(lower)) clocks.insert(name);
            for (std::string_view base : {"rst", "reset", "areset", "sreset", "arst", "srst"}) {
                if (!lower.starts_with(base)) continue;
                auto suffix = lower.substr(base.size());
                if (suffix.empty() || suffix == "_i" || suffix == "_por") resets[name] = false;
                if (suffix == "n" || suffix == "_n" || suffix == "_ni" || suffix == "_n_i" || suffix == "n_i")
                    resets[name] = true;
            }
        }
        leaves(plan, p->getType(), id);
    }
    choices(driver, *compilation, top, design, plan);
    top.body.visit(design);
    if (task.reset) {
        plan.reset = task.reset->value.signal;
        plan.active_low = task.reset->value.polarity == front::Polarity::low;
        if (!bits.contains(plan.reset)) throw std::runtime_error("invalid simulation reset");
    } else if (resets.size() == 1 && (!task.clock || task.clock->value != resets.begin()->first)) {
        plan.inferred_reset = true;
        plan.reset = resets.begin()->first;
        plan.active_low = resets.begin()->second;
    }
    design.edges.erase(plan.reset);
    clocks.erase(plan.reset);
    if (task.clock) {
        plan.clock = task.clock->value;
        if (!bits.contains(plan.clock)) throw std::runtime_error("specify a single input clock for simulation");
    } else if (design.edges.size() == 1) plan.clock = *design.edges.begin();
    else if (clocks.size() == 1) plan.clock = *clocks.begin();
    else if (design.has_edge || !clocks.empty())
        throw std::runtime_error("specify a single input clock for simulation");
    if (!plan.reset.empty() && plan.reset == plan.clock) throw std::runtime_error("invalid simulation reset");
    collect(design, plan);
    if (sv_keyword(plan.top)) plan.top = "\\" + plan.top + " ";
    std::ofstream file(rtl);
    file.exceptions(std::ios::badbit | std::ios::failbit);
    for (auto& tree : driver.syntaxTrees) {
        auto clean = Strip{}.transform(tree);
        // Directives are stripped after preprocessing. Escape identifiers that
        // were legal under an older `begin_keywords dialect.
        SyntaxPrinter printer;
        printer.setIncludeComments(false).setExpandMacros(true).setExpandIncludes(true);
        for (auto it = clean->root().tokens_begin(); it != clean->root().tokens_end(); ++it) {
            auto token = *it;
            if (token.kind == parsing::TokenKind::Identifier && sv_keyword(token.rawText())) {
                for (auto trivia : token.trivia()) printer.print(trivia);
                printer.append("\\").append(token.rawText()).append(" ");
            } else printer.print(token);
        }
        file << printer.str() << '\n';
    }
    return plan;
}

} // namespace crisp::check
