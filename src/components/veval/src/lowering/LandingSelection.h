#pragma once
#include <map>
#include <set>
#include <string>
#include <utility>

namespace veval::verification {
using SourceInstance = std::pair<std::string, std::string>;

// A landing is redundant only when the same source has a deeper check on
// that branch. Use recorded parents, not path spelling or global depth.
inline std::set<SourceInstance> deepestBranchLandings(
    const std::set<SourceInstance> &candidates,
    const std::map<std::string, std::string> &parents) {
    auto leaves = candidates;
    std::set<SourceInstance> visited;
    for (const auto &[source, instance] : candidates) {
        auto parent = parents.find(instance);
        while (parent != parents.end() && !parent->second.empty()) {
            const SourceInstance ancestor{source, parent->second};
            if (!visited.insert(ancestor).second) break;
            leaves.erase(ancestor);
            parent = parents.find(parent->second);
        }
    }
    return leaves;
}

// Only a real counterexample starts another, independent check. Top is an
// explicit strategy; gaps in executable landings do not change ancestry.
inline std::string ancestorRecheck(
    const SourceInstance &current, const std::string &outcome, const std::string &verdict,
    const std::map<SourceInstance, std::string> &jobs,
    const std::map<std::string, std::string> &parents, const std::string &top) {
    if (outcome != "completed" || verdict != "refuted" || current.second == top) return {};
    auto parent = parents.find(current.second);
    std::set<std::string> visited{current.second};
    while (parent != parents.end() && !parent->second.empty() && parent->second != top) {
        if (!visited.insert(parent->second).second) return {};
        const auto job = jobs.find({current.first, parent->second});
        if (job != jobs.end()) return job->second;
        parent = parents.find(parent->second);
    }
    return {};
}
}
