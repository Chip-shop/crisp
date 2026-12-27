#pragma once

#include "front/front.hpp"

namespace crisp::check {

struct Summary {
    std::size_t proved = 0, passed = 0, refuted = 0, unknown = 0;
    std::size_t triggered = 0, not_triggered = 0, never_triggered = 0, unchecked = 0;
    bool error = false, incomplete = false;
    int exit_code() const {
        if (error) return 2;
        if (refuted) return 1;
        if (incomplete || unknown || (!proved && !passed)) return 3;
        return 0;
    }
};

void export_hints(front::Task, const std::filesystem::path&, bool routes, std::size_t rounds = 0);
void run(const front::Task&, Summary&, bool multiple_tasks);

} // namespace crisp::check
