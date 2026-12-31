#include "slang_simulate.h"

#include <slang/ast/ASTVisitor.h>
#include <slang/ast/Compilation.h>
#include <slang/ast/EvalContext.h>
#include <slang/diagnostics/DeclarationsDiags.h>
#include <slang/diagnostics/ExpressionsDiags.h>
#include <slang/diagnostics/ParserDiags.h>
#include <slang/driver/Driver.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <slang/syntax/SyntaxRewriter.h>
#include <slang/syntax/SyntaxTree.h>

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
    void handle(const DefaultClockingReferenceSyntax& n) { remove(n); }
    void handle(const ClockingDeclarationSyntax& n) { remove(n); }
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
        return e->edge == EdgeKind::PosEdge ? input(e->expr) : "";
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
            if (auto name = edge(e); !name.empty()) edges.insert(name);
        }));
    }
    void handle(const ClockingBlockSymbol& b) {
        if (auto name = edge(b.getEvent()); !name.empty()) edges.insert(name);
    }
};

const string dut = "$root.crisp_sim_tb.dut.";
const string monitor = dut + "crisp_shadow.";

struct Unsupported { string reason; };

const Expression& predicate(const AssertionExpr& a) {
    auto* s = a.as_if<SimpleAssertionExpr>();
    if (!s || s->repetition) throw Unsupported{"unsupported sequence or temporal operator"};
    return s->expr;
}

// Build each property separately so an unsupported subtree leaves no shadow logic.
struct PropertyBuilder {
    const Design& design;
    const SimPlan& plan;
    EvalContext context;
    string prefix, registers, updates, constraints, holds;
    std::map<string, string> history;

    PropertyBuilder(const Design& d, const SimPlan& p, const Symbol& scope, unsigned id)
        : design(d), plan(p), context(scope), prefix("p" + to_string(id) + "_") {}

    string save(const string& expr, unsigned width, bool sign = false) {
        if (!width) throw Unsupported{"non-integral history"};
        if (history.contains(expr)) return history.at(expr);
        auto name = prefix + to_string(history.size());
        registers += string("logic ") + (sign ? "signed " : "") + "[" + to_string(width - 1) +
                     ":0] " + name + " = '0;\n";
        updates += name + " <= " + expr + ";\n";
        return history[expr] = monitor + name;
    }

    string render(const Expression& source) {
        const auto& e = source.unwrapImplicitConversions();
        if (auto* v = e.as_if<ValueExpressionBase>(); v && v->symbol.kind != SymbolKind::Parameter &&
            v->symbol.kind != SymbolKind::EnumValue) {
            // Slang terminates each escaped segment with a space, including the last.
            auto path = v->symbol.getHierarchicalPath();
            if (!path.starts_with(plan.top + ".") ||
                (v->symbol.kind != SymbolKind::Variable && v->symbol.kind != SymbolKind::Net))
                throw Unsupported{"unprintable reference " + path};
            return dut + path.substr(plan.top.size() + 1);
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
                auto prev = current;
                for (unsigned n = 0; n < depth; ++n)
                    prev = save(prev, a.type->getBitWidth(), a.type->isSigned());
                auto valid = monitor + "past_valid";
                if (name == "$past")
                    return "(" + valid + " >= " + to_string(depth) + " ? " + prev + " : type(" + prev + ")'('0))";
                valid = "(" + valid + " != 0)";
                if (name == "$stable" || name == "$changed")
                    return string("(") + (name == "$stable" ? "!" : "") + valid +
                           (name == "$stable" ? " || (" : " && (") + current +
                           (name == "$stable" ? " == " : " != ") + prev + "))";
                return "(" + valid + " && (" + prev + "[0] == " + (name == "$rose" ? "0" : "1") +
                       ") && (1'(" + current + ") != " + prev + "[0]))";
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
        auto port = design.input(source, &context);
        if (port.empty() || port == plan.clock || port == plan.reset) return {};
        return "drive_" + port;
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
            auto& arg = *c->arguments().front();
            auto name = target(arg);
            if (!name.empty())
                holds += "if (" + guard + " && " + monitor + "past_valid != 0) " +
                         SimPlan::drive(name, history.at(render(arg)));
        }
        auto draw = [](uint64_t lo, uint64_t hi) {
            return "pick(64'd" + to_string(lo) + ",64'd" + to_string(hi) + ")";
        };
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
            auto bound = number(b->right());
            auto width = b->left().unwrapImplicitConversions().type->getBitWidth();
            if (name.empty() || !bound || !width || width > 64) return;
            uint64_t lo = 0, hi = UINT64_MAX >> (64 - width);
            switch (b->op) {
            case B::LessThanEqual: hi = *bound; break;
            case B::LessThan: hi = *bound - 1; break;
            case B::GreaterThanEqual: lo = *bound; break;
            case B::GreaterThan: lo = *bound + 1; break;
            case B::Equality: lo = hi = *bound; break;
            case B::Inequality:
                if (*bound == 0) ++lo;
                else if (*bound == hi) --hi;
                else {
                    constraints += "if (" + guard + " && !" + render(e) + ") " +
                                   SimPlan::drive(name, "$urandom_range(1) ? " + draw(0, *bound - 1) +
                                                  " : " + draw(*bound + 1, hi));
                    return;
                }
                break;
            default: return;
            }
            constraints += "if (" + guard + " && !" + render(e) + ") " + SimPlan::drive(name, draw(lo, hi));
        }
        if (auto* i = e.as_if<InsideExpression>()) {
            auto name = target(i->left());
            if (name.empty()) return;
            string cases;
            unsigned n = 0;
            for (auto* item : i->rangeList()) {
                auto* range = item->as_if<ValueRangeExpression>();
                auto lo = number(range ? range->left() : *item);
                auto hi = range ? number(range->right()) : lo;
                if (!lo || !hi) return;
                cases += to_string(n++) + ": " + SimPlan::drive(name, draw(*lo, *hi));
            }
            constraints += "if (" + guard + " && !" + render(e) + ") case ($urandom_range(" +
                           to_string(n - 1) + "))\n" + cases + "endcase\n";
        }
    }

    void build(SimPlan& out, const Scope& scope, const string& name, AssertionKind kind,
               const AssertionExpr* body, const Expression* rhs, const TimingControl* timing) {
        const Expression* disable = nullptr;
        const Expression* lhs = nullptr;
        unsigned min_delay = 0, max_delay = 0;
        if (body) {
            while (true) {
                if (auto* clock = body->as_if<ClockingAssertionExpr>()) {
                    if (timing) throw Unsupported{"multiple clocks"};
                    timing = &clock->clocking;
                    body = &clock->expr;
                } else if (auto* d = body->as_if<DisableIffAssertionExpr>()) {
                    if (disable) throw Unsupported{"nested disable"};
                    disable = &d->condition;
                    body = &d->expr;
                } else if (auto* simple = body->as_if<SimpleAssertionExpr>()) {
                    auto* call = predicate(*simple).as_if<AssertionInstanceExpression>();
                    if (!call) break;
                    if (!call->localVars.empty() || call->isRecursiveProperty) throw Unsupported{"local variables or recursion"};
                    body = &call->body;
                } else break;
            }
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
                if (kind == AssertionKind::Assume && step.delay.min != *step.delay.max)
                    throw Unsupported{"assume requires a fixed delay"};
                min_delay += step.delay.min;
                max_delay += *step.delay.max;
                body = step.sequence;
            }
            rhs = &predicate(*body);
            if (!timing)
                if (auto* b = scope.getCompilation().getDefaultClocking(scope))
                    timing = &b->as<ClockingBlockSymbol>().getEvent();
            if (!disable) disable = scope.getCompilation().getDefaultDisable(scope);
        }
        if (timing && timing->kind != TimingControlKind::ImplicitEvent && design.edge(*timing) != plan.clock)
            throw Unsupported{"different or unsupported clock"};
        auto enabled = disable ? "!(" + render(*disable) + ")" : "1'b1";
        auto trigger = enabled + (lhs ? " && (" + render(*lhs) + ")" : "");
        auto result = render(*rhs);
        auto due = trigger;
        string window;
        // Each stage tracks one trigger age. Only an in-window hit retires an assertion.
        for (unsigned age = 0; age < max_delay; ++age) {
            if (age >= min_delay) {
                if (kind == AssertionKind::Assert) due += " && !(" + result + ")";
                else window += "(" + due + ") || ";
            }
            due = enabled + " && " + save(due, 1);
        }
        auto failure = "((" + due + ") && !(" + result + "))";
        if (kind == AssertionKind::Assume) {
            // A post-reset $stable can lock in the last reset draw. Try the
            // undelayed bounds there first, then retry with only active hints.
            auto* binary = rhs->as_if<BinaryExpression>();
            bool bound = rhs->as_if<InsideExpression>() || (binary && OpInfo::isComparison(binary->op));
            if (disable && !lhs && !max_delay && bound) due = "(" + due + " || prime_holds)";
            hint(*rhs, due);
            out.assume_ok += " && !" + failure;
            out.constraints += constraints;
            out.holds += holds;
        } else if (kind == AssertionKind::Assert) {
            out.checks.push_back({name, trigger, failure, false});
        } else {
            out.checks.push_back({name, "(" + window + due + ") && (" + result + ")", "0", true});
        }
        out.registers += registers;
        out.updates += updates;
    }
};

void collect(const Design& design, SimPlan& plan) {
    unsigned id = 0;
    for (auto* process : design.processes) {
        const auto& scope = *process->getParentScope();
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
                if (i && kind != AssertionKind::Assume) throw Unsupported{"immediate assertion"};
                if (nested) throw Unsupported{"procedural control flow"};
                if (process->procedureKind == ProceduralBlockKind::Initial || (i && i->isDeferred))
                    throw Unsupported{"initial or deferred assertion"};
                PropertyBuilder(design, plan, scope.asSymbol(), id).build(
                    plan, scope, name, kind, a ? &a->propertySpec : nullptr, i ? &i->cond : nullptr, timing);
            } catch (const Unsupported& error) {
                (kind == AssertionKind::Assume ? plan.skipped_assumes :
                 kind == AssertionKind::Assert ? plan.skipped_asserts : plan.skipped_covers)
                    .emplace_back(name, error.reason);
            }
        };
        walk(walk, process->getBody(), "", nullptr);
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
    std::set<string> bits, clocks, resets;
    static const std::set<string> conventional{"rst","reset","rst_n","reset_n","rstn","resetn","areset",
        "aresetn","areset_n","srst","srst_n","srstn","arst","arst_n","arstn","sreset","sreset_n"};
    for (auto* port : top.body.getPortList()) {
        auto* p = port->as_if<PortSymbol>();
        if (!p || p->direction != ArgumentDirection::In) continue;
        string name(p->name);
        plan.ports.push_back(name);
        design.inputs.emplace(p->internalSymbol, name);
        if (p->getType().getBitWidth() == 1) {
            bits.insert(name);
            if (conventional.contains(name)) resets.insert(name);
            if (name == "clk" || name == "clock" || name == "aclk") clocks.insert(name);
        }
        leaves(plan, p->getType(), name);
    }
    top.body.visit(design);
    if (task.clock) plan.clock = task.clock->value;
    else if (design.edges.size() == 1) plan.clock = *design.edges.begin();
    else if (clocks.size() == 1) plan.clock = *clocks.begin();
    if (!bits.contains(plan.clock)) throw std::runtime_error("specify a single input clock for simulation");
    if (task.reset) {
        plan.reset = task.reset->value.signal;
        plan.active_low = task.reset->value.polarity == front::Polarity::low;
        if (!bits.contains(plan.reset) || plan.reset == plan.clock) throw std::runtime_error("invalid simulation reset");
    } else if (resets.size() == 1) {
        plan.inferred_reset = true;
        plan.reset = *resets.begin();
        plan.active_low = plan.reset.ends_with("n");
    }
    collect(design, plan);
    std::ofstream file(rtl);
    file.exceptions(std::ios::badbit | std::ios::failbit);
    for (auto& tree : driver.syntaxTrees) {
        auto clean = Strip{}.transform(tree);
        file << SyntaxPrinter().setExpandMacros(true).setExpandIncludes(true).print(*clean).str() << '\n';
    }
    return plan;
}

} // namespace crisp::check
