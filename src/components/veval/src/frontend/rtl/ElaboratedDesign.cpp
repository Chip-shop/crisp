#include "ElaboratedDesign.h"
#include "PortEquations.h"
#include "frontend/sva/SourceProperties.h"
#include "util/verilog/ExpressionPrinter.h"

#include <util/cmdline.h>
#include <util/config.h>
#include <util/invariant.h>
#include <util/message.h>
#include <util/ui_message.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <verilog/verilog_language.h>
#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_frontend_attrs.h>

#include <slang-to-ebmc/slang_frontend.h>

#include <algorithm>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>

namespace veval {
namespace frontend {

namespace {
// Dropping the last owner of a deep shared expression normally recurses
// through the vendor IR destructor. Large array-update chains can overflow
// the process stack after otherwise successful generation. Move children of
// uniquely owned nodes onto an explicit work list before releasing the node.
// Shared nodes are left intact for their other owners; no COW copy is needed.
void releaseIrep(irept& root, std::vector<irept>& pending) {
    pending.push_back(std::move(root));
    while (!pending.empty()) {
        irept node = std::move(pending.back());
        pending.pop_back();
        if (node.read().ref_count != 1) continue;
        for (auto& child : node.get_sub()) pending.push_back(std::move(child));
        for (auto& entry : node.get_named_sub()) pending.push_back(std::move(entry.second));
    }
}
// 1800-2017 6.20.1: a localparam, or a body parameter of a module with a
// parameter port list, cannot be overridden. Mark those values file-local, as
// enum names are, so that local specs do not pass them in #(...). A type
// parameter looks like a typedef: mark the ones that a spec has to pass with
// is_parameter. The native front end keeps the module as it was parsed, where
// localparam and #localparam show what is local. Slang records its own answer
// as #localparam in the items of each elaborated module.
void markParameters(const symbol_tablet& source, symbol_tablet& symbols) {
    struct Names { std::set<irep_idt> local, types; };
    const auto collect = [](const exprt& item, bool isLocal, Names& names) {
        if (!isLocal && ((item.id() != ID_parameter_decl && item.id() != ID_decl) || item.type().id() != ID_type)) return;
        for (const auto& declarator : item.operands())
            (isLocal ? names.local : names.types).insert(declarator.get(ID_base_name));
    };
    std::map<irep_idt, Names> parsed;
    for (const auto& [name, symbol] : source.symbols) {
        if (symbol.type.id() != ID_module_source) continue;
        const auto& module = to_verilog_module_source(symbol.type.find(ID_module_source));
        auto& names = parsed[symbol.base_name];
        for (const auto& item : module.parameter_port_decls()) collect(item, item.get_bool(ID_C_localparam), names);
        for (const auto& item : module.module_items())
            collect(item, item.id() == ID_local_parameter_decl || item.get_bool(ID_C_localparam), names);
    }
    for (const auto& [name, symbol] : source.symbols) {
        if (symbol.type.id() != ID_verilog_module_instance) continue;
        const auto* module = source.lookup(symbol.value.get(ID_module));
        if (module == nullptr) continue;
        Names names;
        if (const auto found = parsed.find(module->base_name); found != parsed.end()) names = found->second;
        else for (const auto& item : module->value.operands()) collect(item, item.get_bool(ID_C_localparam), names);
        const auto prefix = "Verilog::$root." + displayName(id2string(name)) + '.';
        for (const auto& parameter : names.local)
            if (auto* found = symbols.get_writeable(prefix + id2string(parameter)); found && found->is_macro)
                found->is_file_local = true;
        for (const auto& parameter : names.types)
            if (auto* found = symbols.get_writeable(prefix + id2string(parameter)); found && found->is_type)
                found->is_parameter = true;
    }
}

// EBMC's own path from the sources to the transition relation, with the native
// front end or Slang, so that veval reads the design that the solver checks.
class DesignLanguage final : public verilog_ebmc_languaget {
public:
    using verilog_ebmc_languaget::verilog_ebmc_languaget;
    std::set<std::string> moduleNames;

    std::optional<transition_systemt> transition_system() override {
        std::optional<verilog_elaborationt> source;
        elaboration = &source;
        auto system = verilog_ebmc_languaget::transition_system();
        elaboration = nullptr;
        if (!system) return system;
        if (!source) throw std::runtime_error("elaborate: expected one top module");
        for (const auto& entry : source->module_standard) moduleNames.insert(id2string(entry.first));
        auto& symbols = system->symbol_table;
        // EBMC lowers the types of the symbols for its solvers. Products
        // declare ports and values with the types of the source.
        for (const auto& [name, symbol] : source->symbol_table.symbols)
            if (auto* lowered = symbols.get_writeable(name); lowered && !lowered->is_property)
                lowered->type = symbol.type;
        restorePortEquations(*system);
        markParameters(source->symbol_table, symbols);
        sva::readSourceProperties(source->symbol_table, *system);
        return system;
    }
};

// Slang models several clocks or edges in event slots. Lowering reads cycles.
std::optional<verilog_elaborationt> elaborateInCycles(const cmdlinet& cmdline, message_handlert& handler) {
    auto result = slang_elaborate(cmdline, handler);
    if (result && result->semantics.multi_clock)
        throw std::runtime_error("slang frontend: the design has several clocks or clock edges");
    return result;
}
} // namespace

// The frontend reads its options straight off a cmdlinet rather than from a
// struct, so we build one. Keeping that here means the rest of the project
// never has to know hw-cbmc's option spelling.
struct ElaboratedDesign::Impl {
    cmdlinet cmdline;
    std::vector<std::string> argvStrings;
    std::vector<const char*> argv;
    std::unique_ptr<ui_message_handlert> messageHandler;
    std::optional<transition_systemt> transitionSystem;
    std::string topModule;

    ~Impl() {
        if (!transitionSystem) return;
        std::vector<irept> pending;
        pending.reserve(64);
        auto& system = *transitionSystem;
        releaseIrep(system.trans_expr, pending);
        for (auto it = system.symbol_table.begin(); it != system.symbol_table.end(); ++it) {
            auto& symbol = it.get_writeable_symbol();
            releaseIrep(symbol.value, pending);
            releaseIrep(symbol.type, pending);
            releaseIrep(symbol.location, pending);
        }
    }
};

ElaboratedDesign::ElaboratedDesign(std::unique_ptr<Impl> _impl)
    : impl(std::move(_impl)) {}

ElaboratedDesign::ElaboratedDesign(ElaboratedDesign&&) noexcept = default;
ElaboratedDesign& ElaboratedDesign::operator=(ElaboratedDesign&&) noexcept =
    default;
ElaboratedDesign::~ElaboratedDesign() = default;

// langapi keeps one global registry, and anything that prints an expression
// looks a symbol's mode up in it. Registering nothing does not merely lose
// pretty-printing: it trips an invariant and aborts the process. Only Verilog
// is registered, because that is all this project reads.
static void registerLanguages() {
    static bool done = false;
    if (done) return;
    class VerilogLanguage final : public verilog_languaget {
        bool from_expr(const exprt& expr, std::string& code, const namespacet& ns) override {
            code = describeExpression(expr, ns);
            return false;
        }
    };
    register_language([]() -> std::unique_ptr<languaget> { return std::make_unique<VerilogLanguage>(); });
    done = true;
}

// Lowering needs the wiring and the properties. The products go through the
// solver's own front end, and SamplingCheck refuses a property on a clock that
// no flop uses. So where Slang refuses the design, one of its clocks or a
// property in place, use the native reading of the design, if there is one.
ElaboratedDesign ElaboratedDesign::elaborate(const ElaborateOptions& options) {
    if (options.frontend == "native") return read(options);
    std::optional<ElaboratedDesign> design;
    std::string refusal;
    try {
        design = read(options);
        const auto& symbols = design->transitionSystem().symbol_table.symbols;
        if (std::none_of(symbols.begin(), symbols.end(), [](const auto& entry) {
                return entry.second.is_property && !unsupported_property(entry.second.type).empty();
            })) return std::move(*design);
    } catch (const std::runtime_error& error) {
        refusal = error.what();
    }
    auto native = options;
    native.frontend = "native";
    native.verbosity = 0;
    const cbmc_invariants_should_throwt throwing;
    try {
        auto result = read(native);
        result.slangRefused = true;
        return result;
    } catch (const std::runtime_error&) {
    } catch (const invariant_failedt&) {
    }
    if (!design) throw std::runtime_error(refusal);
    return std::move(*design);
}

ElaboratedDesign ElaboratedDesign::read(const ElaborateOptions& options) {
    registerLanguages();

    if (options.top.empty())
        throw std::runtime_error("elaborate: a top module is required");
    if (options.files.empty())
        throw std::runtime_error("elaborate: no design files given");

    auto impl = std::make_unique<Impl>();
    impl->topModule = options.top;

    impl->argvStrings = {"veval", "--systemverilog"};
    if (options.allowConstantOobRead) impl->argvStrings.push_back("--allow-constant-oob-read");
    if (options.frontend != "native")
        impl->argvStrings.insert(impl->argvStrings.end(),
                                 {"--frontend", options.frontend, "--slang-clock-mode", "auto"});
    impl->argvStrings.push_back("--top");
    impl->argvStrings.push_back(options.top);
    for (const auto& path : options.includePaths) {
        impl->argvStrings.push_back("-I");
        impl->argvStrings.push_back(path);
    }
    for (const auto& define : options.defines) {
        impl->argvStrings.push_back("-D");
        impl->argvStrings.push_back(define);
    }
    for (const auto& file : options.files) impl->argvStrings.push_back(file);

    impl->argv.reserve(impl->argvStrings.size());
    for (const auto& s : impl->argvStrings) impl->argv.push_back(s.c_str());

    const char* spec =
        "(top):(module):I:D:(systemverilog)(reset):(ignore-initial)"
        "(initial-zero)(allow-constant-oob-read)(frontend):(slang-clock-mode):";
    if (impl->cmdline.parse(static_cast<int>(impl->argv.size()),
                            impl->argv.data(), spec))
        throw std::runtime_error("elaborate: could not set up the frontend");
    impl->messageHandler =
        std::make_unique<ui_message_handlert>(impl->cmdline, "veval");
    impl->messageHandler->set_verbosity(options.verbosity);

    config.set(impl->cmdline);

    // The frontend signals failure by throwing a string, a char*, a bare int
    // or an ebmc_errort -- the last of which derives from nothing, so a
    // catch(std::exception) does not see it and the process terminates.
    // Translate them all so callers see one exception type.
    DesignLanguage languages(impl->cmdline, *impl->messageHandler);
    try {
        if (options.frontend != "native") languages.typed_frontend = elaborateInCycles;
        impl->transitionSystem = languages.transition_system();
    } catch (const ebmc_errort& error) {
        std::ostringstream what;
        what << error.what();
        throw std::runtime_error(
            what.str().empty() ? "module '" + options.top +
                                     "' did not elaborate"
                               : what.str());
    } catch (const std::string& error) {
        throw std::runtime_error(error);
    } catch (const char* error) {
        throw std::runtime_error(error);
    } catch (int) {
        throw std::runtime_error("module '" + options.top +
                                 "' did not elaborate");
    }

    if (!impl->transitionSystem.has_value())
        throw std::runtime_error("module '" + options.top +
                                 "' did not elaborate");

    ElaboratedDesign result(std::move(impl));
    result.moduleNames = std::move(languages.moduleNames);
    return result;
}

const transition_systemt& ElaboratedDesign::transitionSystem() const {
    return *impl->transitionSystem;
}

message_handlert& ElaboratedDesign::messageHandler() const {
    return *impl->messageHandler;
}

std::string displayName(const std::string& text) {
    static const std::string prefixes[] = {"Verilog::$root.", "Verilog::",
                                           "VHDL::", "SMV::"};

    auto result = text;
    for (const auto& prefix : prefixes) {
        // Keep the historical pass order. A removal can expose a different
        // language prefix for the next pass, but must not rescan to its left.
        // Copy rather than erase: four linear passes, including long terms.
        // Bulk searches also avoid a compare at every byte of ordinary names.
        auto match = result.find(prefix);
        if (match == std::string::npos) continue;
        std::string next;
        next.reserve(result.size());
        std::size_t pos = 0;
        do {
            next.append(result, pos, match - pos);
            pos = match + prefix.size();
            match = result.find(prefix, pos);
        } while (match != std::string::npos);
        next.append(result, pos, std::string::npos);
        result.swap(next);
    }
    return result;
}

}  // namespace frontend
}  // namespace veval
