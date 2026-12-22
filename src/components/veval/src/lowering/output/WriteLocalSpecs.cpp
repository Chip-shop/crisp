#include "WriteLocalSpecs.h"

#include "frontend/rtl/ElaboratedDesign.h"
#include "util/verilog/ExpressionPrinter.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <verilog/verilog_types.h>

#include <fcntl.h>
#include <unistd.h>

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>

namespace veval {
namespace lowering {

namespace {

std::string display(const irep_idt& id) {
    return frontend::displayName(id2string(id));
}

// Map specialized module/instance names to filesystem-safe stems.
std::string sanitize(const std::string& name) {
    std::string out;
    out.reserve(name.size());
    for (char ch : name)
        out += (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_')
                   ? ch
                   : '_';
    return out;
}

// Escaped Verilog identifiers require the trailing space.
std::string identifier(const std::string& name) {
    bool plain = !name.empty() && !std::isdigit(static_cast<unsigned char>(name[0]));
    for (char ch : name)
        plain = plain &&
                (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_');
    return plain ? name : "\\" + name + " ";
}

std::string bareName(const symbol_exprt& port) {
    auto name = display(port.get_identifier());
    auto dot = name.rfind('.');
    return dot == std::string::npos ? name : name.substr(dot + 1);
}

struct Port {
    std::string name;
    bool isOutput;
    std::size_t width;
    bool isSigned = false;
    const frontend::VerilogTypeDeclaration* type = nullptr;
};

std::string portDeclaration(const Port& port) {
    std::ostringstream out;
    out << (port.isOutput ? "output " : "input ");
    if (port.type)
        return out.str() + port.type->declare(identifier(port.name));
    out << "logic";
    if (port.isSigned) out << " signed";
    if (port.width > 1) out << " [" << port.width - 1 << ":0]";
    out << " " << port.name;
    return out.str();
}

std::string clockPort(const InstanceEdge& edge) {
    for (const auto& binding : edge.bindings) {
        if (binding.isOutput) continue;
        auto base = bareName(binding.port);
        if (base == "clock" || base.compare(0, 3, "clk") == 0) return base;
    }
    return {};
}

std::size_t totalBits(const typet& type) {
    if (type.id() == ID_bool) return 1;
    if (can_cast_type<bitvector_typet>(type)) return to_bitvector_type(type).get_width();
    if (type.id() == ID_array) {
        const auto size = numeric_cast<mp_integer>(to_array_type(type).size());
        const auto element = totalBits(to_array_type(type).element_type());
        return size && element ? static_cast<std::size_t>(size->to_ulong()) * element : 0;
    }
    if (type.id() == ID_struct) {
        std::size_t sum = 0;
        for (const auto& component : to_struct_type(type).components()) {
            const auto bits = totalBits(component.type());
            if (bits == 0) return 0;
            sum += bits;
        }
        return sum;
    }
    return 0;
}

std::vector<Port> declaredPorts(const InstanceEdge& edge,
                                const namespacet& ns) {
    std::vector<Port> declared;
    std::set<irep_idt> seen;
    for (const auto& binding : edge.bindings) {
        auto id = binding.port.get_identifier();
        if (!seen.insert(id).second) continue;
        const symbolt* symbol = nullptr;
        if (ns.lookup(id, symbol)) continue;
        if (!symbol->is_input && !symbol->is_output) continue;
        const auto& type = symbol->type;
        std::size_t width = totalBits(type);
        if (width == 0) width = 1;
        const auto name = bareName(binding.port);
        const auto typed = edge.productPortTypes.find(name);
        declared.push_back({name, symbol->is_output, width, type.id() == ID_signedbv,
                            typed == edge.productPortTypes.end() ? nullptr : &typed->second});
    }
    return declared;
}

// `port == value' for a constant input. A value of another width than the port
// is converted first: the equality could not hold otherwise.
std::string constantText(const ConstantBinding& binding, const namespacet& ns) {
    const auto bits = [](const typet& t) -> std::size_t {
        return t.id() == ID_bool ? 1 : can_cast_type<bitvector_typet>(t) ? to_bitvector_type(t).get_width() : 0;
    };
    const exprt* inner = &binding.value;
    while (inner->id() == ID_typecast) inner = &to_typecast_expr(*inner).op();
    const auto type = binding.subject().type();
    const bool sameWidth = bits(inner->type()) != 0 && bits(inner->type()) == bits(type);
    const auto value = sameWidth ? binding.value
                                 : simplify_expr(typecast_exprt::conditional_cast(binding.value, type), ns);
    return binding.localName() + " == " + frontend::productExpression(frontend::prepareTypedPrint(value), ns);
}

// Where the landing comes from.
void writeOrigin(std::ostream& out, const PropertyLanding& landing) {
    out << "\n  // from: " << landing.property << "\n";
    if (landing.abortDropped)
        out << "  // Without its `disable iff': stronger, so a counterexample may not hold for the source.\n";
    for (const auto& definition : landing.definitions) out << "  //   " << definition << "\n";
    for (const auto& [signal, port] : landing.bindings) out << "  //   " << signal << " -> " << port << "\n";
}

}  // namespace

void prepareLocalPortTypes(std::vector<InstanceEdge>& edges, const namespacet& ns) {
    frontend::VerilogTypePrinter printer(ns);
    const auto needsType = [](const typet& type) {
        return type.id() == ID_array || type.id() == ID_struct || type.id() == ID_union ||
               type.get(ID_C_verilog_type) == ID_verilog_enum;
    };
    for (auto& edge : edges) {
        const auto prefix = edge.instance + ".";
        for (const auto& binding : edge.bindings) {
            const auto& port = binding.port;
            if (!needsType(port.type())) continue;
            const auto shown = display(port.get_identifier());
            if (shown.compare(0, prefix.size(), prefix) != 0) continue;
            const auto name = shown.substr(prefix.size());
            if (!edge.ports.count(name) || edge.productPortTypes.count(name)) continue;
            auto type = printer.spelling(port.type());
            if (!type) {
                edge.productPortError = "port " + name +
                    " has no unambiguous package or $unit type declaration "
                    "that the local wrapper can use";
                break;
            }
            edge.productPortTypes.emplace(name, std::move(*type));
        }
    }
}

std::vector<LocalSpecProduct> writeModuleSpecs(const LoweredDesign& design, const namespacet& ns,
                                              const ModuleSpecOptions& options) {
    std::map<std::string, std::vector<const PropertyLanding*>> byInstance;
    std::set<std::string> checked;
    for (const auto& landing : design.landings) {
        if (!landing.refusal.empty() || landing.isResetContract) continue;
        byInstance[landing.edge->instance].push_back(&landing);
        if (!landing.isAssumption) checked.insert(landing.edge->instance);
    }
    std::map<std::string, std::size_t> instances;
    for (const auto& edge : design.edges) ++instances[edge.module];

    std::filesystem::create_directories(options.outDir);
    std::vector<LocalSpecProduct> products;
    std::set<std::string> wrappers;
    for (auto& [instance, landings] : byInstance) {
        if (!checked.count(instance)) continue;
        const auto& edge = *landings.front()->edge;

        // Two instances of a module have different parameters and assumptions.
        auto wrapper = sanitize(instances[edge.module] > 1 ? edge.module + "__" + instance : edge.module);
        if (wrapper.size() > 200) wrapper = wrapper.substr(0, 180) + "__" + std::to_string(products.size());
        wrapper += "_spec";
        if (!wrappers.insert(wrapper).second) throw std::runtime_error("two products have the name " + wrapper);

        const auto ports = declaredPorts(edge, ns);
        auto clock = options.clockPort.empty() ? clockPort(edge) : options.clockPort;
        if (!options.clockPort.empty()) {
            const auto port = std::find_if(ports.begin(), ports.end(), [&](const Port& p) { return p.name == clock; });
            if (port == ports.end() || port->isOutput || port->width != 1)
                throw std::runtime_error("--clock " + clock + ": expected a one-bit input port at " + instance);
        }
        const bool ownClock = clock.empty();
        if (ownClock) clock = "clk";

        const auto path = std::filesystem::path(options.outDir) / (wrapper + ".sv");
        LocalSpecProduct product{path.string(), instance, edge.depth, wrapper, clock, {}};
        std::ofstream out(path);
        out << "// GENERATED by veval. Do not edit.\n"
            << "// module:   " << edge.module << "\n"
            << "// instance: " << instance << ", " << edge.depth << " below " << options.top << "\n"
            << "//\n"
            << "// Each assertion is a property of " << options.top << " in the names of this module.\n"
            << "// Undoing the bindings listed above it gives back the source sentence, so a\n"
            << "// proof for this module alone proves the source property.\n";
        if (ownClock) out << "// The module has no clock port: `clk' only samples the properties.\n";
        out << "\nmodule " << wrapper << "(\n";
        const char* separator = "";
        if (ownClock) {
            out << "    input logic clk";
            separator = ",\n";
        }
        for (const auto& port : ports) {
            out << separator << "    " << portDeclaration(port);
            separator = ",\n";
        }
        out << "\n);\n\n  " << identifier(edge.module);
        if (!edge.parameters.empty()) {
            separator = " #(";
            for (const auto& [parameter, value] : edge.parameters) {
                out << separator << "." << parameter << "(" << value << ")";
                separator = ", ";
            }
            out << ")";
        }
        out << " u_dut(\n";
        separator = "";
        for (const auto& port : ports) {
            out << separator << "      ." << port.name << "(" << port.name << ")";
            separator = ",\n";
        }
        out << "\n  );\n";

        std::set<std::string> labels{"u_dut", "clk"};
        for (const auto& port : ports) labels.insert(port.name);
        const auto constants = constantInputBindings(edge, ns);
        if (!constants.empty()) out << "\n  // The design ties these inputs to constants.\n";
        for (std::size_t i = 0; i < constants.size(); ++i) {
            const auto label = "sigma_tie_" + std::to_string(i);
            labels.insert(label);
            out << "  " << label << ": assume property (@(posedge " << clock << ")\n      "
                << constantText(constants[i], ns) << ");\n";
        }
        if (const auto found = design.premises.find(instance); found != design.premises.end()) {
            const auto fresh = [&](std::string name) {
                while (!labels.insert(name).second) name += "_";
                return name;
            };
            out << "\n  // The design guarantees these facts to the instance.\n";
            std::string started;  // set after the initial state
            for (const auto& premise : found->second) {
                const bool initial = premise.source == environment::Premise::Source::ResetContract;
                if (initial && started.empty()) {
                    started = fresh("veval_started");
                    out << "  reg " << started << " = 0;\n  always @(posedge " << clock << ") " << started << " <= 1;\n";
                }
                out << "  // " << premise.shown << "\n  " << fresh("premise") << ": assume property (@(posedge " << clock
                    << ")\n      " << (initial ? started + " || " : "") << "(" << premise.expression << "));\n";
            }
        }

        std::stable_partition(landings.begin(), landings.end(),
                              [](const PropertyLanding* landing) { return landing->isAssumption; });
        std::map<std::string, std::string> functions;
        for (const auto* landing : landings) {
            // EBMC calls an assertion without a label assert.1.
            auto label = sanitize(landing->property.substr(landing->property.rfind('.') + 1));
            if (std::isdigit(static_cast<unsigned char>(label[0]))) label = "property_" + label;
            while (!labels.insert(label).second) label += "_";
            // The name of a function is a hash of its definition.
            for (const auto& [name, definition] : landing->functions) {
                const auto [known, isNew] = functions.emplace(name, definition);
                if (isNew) out << '\n' << definition;
                else if (known->second != definition) throw std::runtime_error("two functions have the name " + name);
            }
            auto text = landing->text;
            if (!landing->declarations.empty()) {
                const auto rule = "__cf_rule_" + label;
                out << "\n  property " << rule << ";\n    " << landing->declarations << "\n    " << text
                    << ";\n  endproperty\n";
                text = rule;
            }
            writeOrigin(out, *landing);
            out << "  " << label << ": " << (landing->isAssumption ? "assume" : "assert") << " property (@(posedge "
                << clock << ")\n      " << text << ");\n";
            if (!landing->isAssumption) product.assertions.push_back({landing->property, label});
        }
        out << "\nendmodule\n";
        out.close();
        if (!out) throw std::runtime_error("cannot write " + path.string());
        const int file = ::open(path.c_str(), O_RDONLY | O_CLOEXEC);
        const bool isStored = file >= 0 && ::fsync(file) == 0;
        if (file >= 0) ::close(file);
        if (!isStored) throw std::runtime_error("cannot flush output " + path.string());
        products.push_back(std::move(product));
    }
    return products;
}

}  // namespace lowering
}  // namespace veval
