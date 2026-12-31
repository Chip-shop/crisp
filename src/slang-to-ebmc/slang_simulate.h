#pragma once

#include "../front/front.hpp"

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
    std::vector<std::string> ports;
    std::vector<Leaf> inputs;
    std::vector<Check> checks;
    std::vector<std::pair<std::string, std::string>> skipped_assumes, skipped_asserts, skipped_covers;
    std::string registers, updates, constraints, holds, assume_ok = "1'b1";
};

// Elaborate one compilation unit and write its assertion-free copy for Verilator.
SimPlan plan_simulation(const front::Task&, const std::filesystem::path& rtl);

} // namespace crisp::check
