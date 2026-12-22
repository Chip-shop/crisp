#include "frontend/rtl/ElaboratedDesign.h"

#include <ebmc/transition_system.h>
#include <util/arith_tools.h>
#include <util/format_expr.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/substitute_symbols.h>
#include <verilog/verilog_types.h>

#include <iostream>
#include <map>
#include <optional>
#include <stdexcept>

namespace {
exprt element(const exprt& array, unsigned index) {
    const auto& type = to_verilog_array_type(array.type());
    return index_exprt{array, from_integer(index, type.index_type()), type.element_type()};
}

using Bindings = std::map<irep_idt, exprt>;

// The value of a one-bit expression once every variable is bound.
bool bit(exprt value, const Bindings& bindings, const namespacet& ns) {
    if (auto replaced = substitute_symbols(bindings, value)) value = std::move(*replaced);
    value = simplify_expr(std::move(value), ns);
    if (value != from_integer(0, value.type()) && value != from_integer(1, value.type()))
        throw std::runtime_error("not a constant: " + format_to_string(value));
    return value == from_integer(1, value.type());
}

void checkMixed(const transition_systemt& system, std::string top) {
    const namespacet ns(system.symbol_table);
    const auto prefix = "Verilog::$root." + top + ".";
    const auto& lane = ns.lookup(prefix + "lane");
    const auto& input = ns.lookup(prefix + "d");
    if (lane.is_state_var || lane.is_lvalue)
        throw std::runtime_error("mixed array must remain observable as a wire");

    std::optional<exprt> driver;
    system.trans_expr.invar().visit_pre([&](const exprt& e) {
        if (e.id() == ID_equal && to_equal_expr(e).lhs() == lane.symbol_expr()) driver = to_equal_expr(e).rhs();
    });
    if (!driver) throw std::runtime_error("mixed array lost its drivers");
    const auto array = [&](bool head, bool tail) {
        const auto& type = to_array_type(lane.type);
        return array_exprt{{from_integer(head, type.element_type()), from_integer(tail, type.element_type())}, type};
    };
    const bool comb = top == "mixed_comb";
    if (comb) {
        if (system.trans_expr.trans() != true_exprt{})
            throw std::runtime_error("combinational array introduced state");
        for (bool d : {false, true}) {
            const Bindings bindings{{input.name, from_integer(d, input.type)}, {lane.name, array(d, false)}};
            if (bit(element(*driver, 0), bindings, ns) != d || bit(element(*driver, 1), bindings, ns) == d)
                throw std::runtime_error("mixed array lost a visible element driver");
        }
        return;
    }

    const auto& next = to_equal_expr(system.trans_expr.trans());
    const auto& storage = ns.lookup(next.lhs().get(ID_identifier));
    if (!storage.is_state_var || storage.name == lane.name)
        throw std::runtime_error("registered element has no private storage");
    const auto& init = to_equal_expr(system.trans_expr.init());

    // Bind the wire head and the stored elements independently. The visible
    // tail is the stored tail, and the stored head is never visible. The next
    // tail must read today's d, and feed back today's tail.
    for (bool d : {false, true}) {
        for (bool tail : {false, true}) {
            for (bool head : {false, true}) {
                const Bindings bindings{{input.name, from_integer(d, input.type)},
                                        {lane.name, array(d, tail)}, {storage.name, array(head, tail)}};
                if (bit(element(*driver, 0), bindings, ns) != d || bit(element(*driver, 1), bindings, ns) != tail)
                    throw std::runtime_error("mixed array lost a visible element driver");
                if (bit(element(next.rhs(), 1), bindings, ns) != (d != tail))
                    throw std::runtime_error("wrong registered update: " + format_to_string(next.rhs()));
                if (bit(init, bindings, ns) == tail)
                    throw std::runtime_error("the initial tail must be zero: " + format_to_string(init));
            }
        }
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const std::string top = argv[1];
    try {
        veval::frontend::ElaborateOptions options;
        options.top = top;
        options.files = {argv[2]};
        options.frontend = argv[3];
        const auto design = veval::frontend::ElaboratedDesign::elaborate(options);
        checkMixed(design.transitionSystem(), top);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
