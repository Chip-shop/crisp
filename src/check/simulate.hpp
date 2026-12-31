#pragma once

#include "engine.hpp"

namespace crisp::check {

struct Simulation {
    struct Result {
        std::string name, skipped;
        bool cover = false, triggered = false;
        std::filesystem::path witness;
    };
    std::vector<Result> properties;
    std::vector<std::pair<std::string, std::string>> skipped_assumes;
    std::vector<std::filesystem::path> traces;
    std::optional<front::Reset> inferred_reset;
    std::uint64_t cycles = 0;
    bool complete = false, exhausted = false;
};

Simulation run_sva_simulation(const front::Task&, const std::filesystem::path&, Deadline, bool check_asserts);

} // namespace crisp::check
