#pragma once

#include "../front/front.hpp"
#include <map>

namespace crisp::check {

struct SimPlan {
    // Explicitly convert randomized bits to the elaborated leaf type, including enums.
    static std::string drive(const std::string& target, const std::string& value) {
        return target + " = type(" + target + ")'(" + value + ");\n";
    }

    struct Leaf {
        std::string path;
        unsigned width;
    };
    struct Check {
        std::string name, trigger, failure;
        bool cover;
    };
    std::string top, clock, reset;
    bool active_low = false, inferred_reset = false;
    // Index the harness signals so escaped names cannot collide after sanitizing.
    std::map<std::string, std::string> ports;
    std::string signal(const std::string& port) const {
        return port.empty() ? "" : ports.at(port);
    }
    // Harness id to hierarchical DUT path for undriven formal choices.
    std::map<std::string, std::string> choices;
    std::vector<Leaf> inputs;
    std::vector<Check> checks;
    std::vector<std::pair<std::string, std::string>> skipped_assumes, skipped_asserts, skipped_covers;
    std::string registers, initials, updates, constraints, holds, assume_ok = "1'b1";
};

// Elaborate one compilation unit and write its assertion-free copy for Verilator.
SimPlan plan_simulation(const front::Task&, const std::filesystem::path& rtl);

} // namespace crisp::check
