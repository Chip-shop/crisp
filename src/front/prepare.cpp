#include "parse.hpp"

#include <algorithm>
#include <charconv>
#include <fstream>
#include <iterator>
#include <limits>
#include <functional>
#include <map>
#include <set>
#include <thread>

namespace crisp::front {
namespace {

namespace fs = std::filesystem;
using detail::Diagnostic;

// The kernel prints a sorted list of disjoint ranges, for example 0-3,8,10-11.
std::optional<std::uint64_t> count_cpus(std::string_view list) {
    std::uint64_t total = 0;
    const auto take_number = [&](std::uint64_t& value) {
        const auto parsed = std::from_chars(list.data(), list.data() + list.size(), value);
        if (parsed.ec != std::errc{}) return false;
        list.remove_prefix(static_cast<std::size_t>(parsed.ptr - list.data()));
        return true;
    };
    while (!list.empty()) {
        std::uint64_t first;
        if (!take_number(first)) return {};
        auto last = first;
        if (!list.empty() && list.front() == '-') {
            list.remove_prefix(1);
            if (!take_number(last) || last < first) return {};
        }
        if (last - first >= std::numeric_limits<std::uint64_t>::max() - total) return {};
        total += last - first + 1;
        if (list.empty()) return total;
        if (list.front() != ',') return {};
        list.remove_prefix(1);
    }
    return {};
}

std::uint64_t available_cpus() {
    std::ifstream status("/proc/self/status");
    const std::string key = "Cpus_allowed_list:";
    for (std::string line; std::getline(status, line);) {
        if (line.compare(0, key.size(), key) != 0) continue;
        const auto start = line.find_first_not_of(" \t", key.size());
        if (start != line.npos) {
            if (auto count = count_cpus(std::string_view(line).substr(start))) return *count;
        }
        break;
    }
    return std::max(1u, std::thread::hardware_concurrency());
}

template<class T>
void inherit(Setting<T>& field, const Setting<T>& common) {
    if (!field.source) field = common;
}

template<class T>
void inherit(std::optional<Setting<T>>& field, const std::optional<Setting<T>>& common) {
    if (!field) field = common;
}

template<class T>
void merge_list(std::vector<Setting<T>>& local, const std::vector<Setting<T>>& common) {
    std::vector<Setting<T>> merged;
    merged.reserve(local.size() + common.size());
    std::merge(local.begin(), local.end(), common.begin(), common.end(), std::back_inserter(merged),
               [](const auto& a, const auto& b) { return a.source->line < b.source->line; });
    local = std::move(merged);
}

void merge(Task& task, const Task& common) {
    inherit(task.top, common.top);
    inherit(task.clock, common.clock);
    inherit(task.reset, common.reset);
    inherit(task.mode, common.mode);
    inherit(task.level, common.level);
    inherit(task.smart, common.smart);
    inherit(task.veval, common.veval);
    inherit(task.haggis, common.haggis);
    inherit(task.undriven, common.undriven);
    inherit(task.rtl_mode, common.rtl_mode);
    inherit(task.frontend, common.frontend);
    inherit(task.multi_clock, common.multi_clock);
    inherit(task.four_state, common.four_state);
    inherit(task.certify, common.certify);
    inherit(task.clock_gate_contract, common.clock_gate_contract);
    inherit(task.depth, common.depth);
    inherit(task.seed, common.seed);
    inherit(task.thread, common.thread);
    inherit(task.timeout_seconds, common.timeout_seconds);
    inherit(task.ram_mib, common.ram_mib);
    inherit(task.goal, common.goal);
    merge_list(task.files, common.files);
    merge_list(task.includes, common.includes);
    merge_list(task.defines, common.defines);
    merge_list(task.params, common.params);
    merge_list(task.properties, common.properties);
    merge_list(task.undriven_overrides, common.undriven_overrides);
}

[[noreturn]] void conflict(const std::optional<SourceLocation>& a, const std::optional<SourceLocation>& b,
                           const std::string& message) {
    // A CLI flag can conflict with an implicit default, with no SALT line.
    const auto line = std::max(a ? a->line : 0, b ? b->line : 0);
    throw Diagnostic{line ? std::optional{line} : std::nullopt, "[options] " + message};
}

void check_slang_options(const Task& task) {
    const bool forced = task.multi_clock.value == MultiClock::on;
    if (!forced && !task.four_state.value) return;
    const auto& source = forced ? task.multi_clock.source : task.four_state.source;
    const std::string option = forced ? "multi-clock" : "four-state";
    if (task.frontend.value != Frontend::slang)
        conflict(source, task.frontend.source, option + " requires frontend slang");
    if (task.mode.value != Mode::bmc)
        conflict(source, task.mode.source, option + " requires mode bmc");
    if (!task.depth)
        conflict(source, task.mode.source, option + " requires an explicit depth");
    if (task.depth->value > std::numeric_limits<unsigned>::max())
        conflict(source, task.depth->source, "depth exceeds the maximum EBMC can represent");
    if (task.level.value == Level::bit)
        conflict(source, task.level.source, option + " conflicts with level bit; expected level auto or word");
    if (task.clock_gate_contract)
        conflict(source, task.clock_gate_contract->source, option + " conflicts with clock-gate-contract");
    if (task.reset)
        conflict(source, task.reset->source, option + " conflicts with reset");
    if (task.undriven.value == Undriven::constant)
        conflict(source, task.undriven.source, option + " conflicts with undriven const");
    if (!task.undriven_overrides.empty())
        conflict(source, task.undriven_overrides.front().source, option + " conflicts with per-signal undriven");
    if (task.smart.value != ToolUse::off)
        conflict(source, task.smart.source, option + " requires smart off");
    if (task.veval.value != ToolUse::off)
        conflict(source, task.veval.source, option + " requires veval off");
    if (task.haggis.value != ToolUse::off)
        conflict(source, task.haggis.source, option + " requires haggis off");
    for (const auto& file : task.files) {
        const auto ext = file.value.extension();
        if (ext != ".sv" && ext != ".v")
            conflict(source, file.source, option + " requires .v or .sv sources");
    }
}

void check_options(Task& task) {
    if (!task.undriven_overrides.empty()) {
        const auto& source = task.undriven_overrides.front().source;
        if (task.mode.value == Mode::compose)
            conflict(source, task.mode.source, "per-signal undriven does not apply to mode compose");
        if (task.smart.value != ToolUse::off)
            conflict(source, task.smart.source, "per-signal undriven requires smart off");
        if (task.veval.value != ToolUse::off)
            conflict(source, task.veval.source, "per-signal undriven requires veval off");
        if (task.haggis.value != ToolUse::off)
            conflict(source, task.haggis.source, "per-signal undriven requires haggis off");
        std::set<std::string> signals;
        for (const auto& setting : task.undriven_overrides)
            if (!signals.insert(setting.value.signal).second)
                conflict(setting.source, {}, "duplicate undriven override for '" + setting.value.signal + "'");
    }
    if (task.clock_gate_contract) {
        const auto& source = task.clock_gate_contract->source;
        if (task.frontend.value != Frontend::slang)
            conflict(source, task.frontend.source, "clock-gate-contract requires frontend slang");
        if (task.reset)
            conflict(source, task.reset->source, "clock-gate-contract conflicts with reset");
        if (task.smart.value != ToolUse::off)
            conflict(source, task.smart.source, "clock-gate-contract requires smart off");
        if (task.veval.value != ToolUse::off)
            conflict(source, task.veval.source, "clock-gate-contract requires veval off");
        if (task.haggis.value != ToolUse::off)
            conflict(source, task.haggis.source, "clock-gate-contract requires haggis off");
    }
    if (task.certify.value && task.veval.value != ToolUse::off)
        conflict(task.certify.source, task.veval.source, "certify on requires veval off");
    const auto mode = task.mode.value;
    if (mode == Mode::simulate) {
        const auto reject = [&](const auto& option, const char* reason) {
            conflict(task.mode.source, option.source, std::string("mode simulate ") + reason);
        };
        if (task.certify.value) reject(task.certify, "requires certify off");
        if (task.frontend.value != Frontend::slang) reject(task.frontend, "requires frontend slang");
        if (task.level.value != Level::automatic) reject(task.level, "requires level auto");
        for (const auto* tool : {&task.smart, &task.veval, &task.haggis})
            if (tool->value != ToolUse::off) reject(*tool, "requires smart, veval and haggis off");
        if (task.clock_gate_contract) reject(*task.clock_gate_contract, "conflicts with clock-gate-contract");
        if (!task.undriven_overrides.empty()) reject(task.undriven_overrides.front(), "cannot override undriven signals");
        if (!task.depth) task.depth = Setting<std::uint64_t>{256, {}};
        if (task.depth->value > std::numeric_limits<int>::max()) reject(*task.depth, "depth exceeds simulation limit");
        return;
    }
    if (task.seed.source && task.haggis.value == ToolUse::off)
        conflict(task.seed.source, task.mode.source, "seed requires mode simulate or haggis on or only");
    // level word uses EBMC's word-level SMT, which only BMC and k-induction
    // have; mode auto currently runs BDDs.
    if ((mode == Mode::automatic || mode == Mode::bdd || mode == Mode::pdr) && task.level.value == Level::word)
        conflict(task.mode.source, task.level.source, "mode " + std::string(spelling(mode)) +
                 " conflicts with level word; expected level auto or bit, or mode bmc or kind");
    // EBMC's --aig dispatches to bounded checking; it has no bit-level k-induction.
    if (mode == Mode::kind && task.level.value == Level::bit)
        conflict(task.mode.source, task.level.source,
                 "mode kind conflicts with level bit; expected level auto or word, or mode bmc or pdr");
    const Setting<ToolUse>* exclusive = nullptr;
    for (const auto* tool : {&task.smart, &task.veval, &task.haggis}) {
        if (tool->value != ToolUse::only) continue;
        if (exclusive)
            conflict(exclusive->source, tool->source, "expected at most one of smart, veval and haggis set to only");
        exclusive = tool;
    }
    // veval only checks each landing with mode, level, depth and properties (spec 25).
    if (task.smart.value == ToolUse::only) {
        const auto& only = task.smart.source;
        if (task.mode.source) conflict(only, task.mode.source, "smart only requires mode to be omitted");
        if (task.level.source) conflict(only, task.level.source, "smart only requires level to be omitted");
        if (task.depth) conflict(only, task.depth->source, "smart only requires depth to be omitted");
        if (!task.properties.empty())
            conflict(only, task.properties.front().source, "smart only requires properties to be omitted");
    }
    const bool has_depth = mode == Mode::bmc || mode == Mode::kind;
    if (task.depth && !has_depth)
        conflict(task.depth->source, task.mode.source, "depth requires mode bmc, kind or simulate");
    if (!task.depth && has_depth) task.depth = Setting<std::uint64_t>{20, {}};
}

[[noreturn]] void obligation_error(const Setting<std::string>& at, const std::string& obligation,
                                   const std::string& message) {
    throw Diagnostic{at.source ? std::optional<std::size_t>(at.source->line) : std::nullopt,
                     "[obligation " + obligation + "] " + message};
}

// Spec 47 rule 3: the use graph is acyclic and refers only to earlier
// obligations, so file order is a topological order. past may refer to any obligation: each use then goes to an
// earlier cycle, or stays in the cycle and goes to an earlier obligation (McMillan's circular rule).
void check_uses(const std::vector<Obligation>& obligations) {
    std::map<std::string, std::size_t> index;
    for (std::size_t i = 0; i < obligations.size(); ++i) index.emplace(obligations[i].name.value, i);
    // Report a cycle with its path before a forward reference.
    std::vector<int> state(obligations.size(), 0); // 0 unvisited, 1 on the path, 2 done
    std::vector<std::size_t> path;
    std::function<void(std::size_t)> visit = [&](std::size_t node) {
        state[node] = 1;
        path.push_back(node);
        for (const auto& use : obligations[node].uses) {
            const auto next = index.find(use.value);
            if (next == index.end()) continue;
            if (state[next->second] == 1) {
                std::string cycle;
                const auto start = std::find(path.begin(), path.end(), next->second);
                for (auto it = start; it != path.end(); ++it) cycle += obligations[*it].name.value + " -> ";
                obligation_error(use, obligations[node].name.value, "use cycle: " + cycle + use.value +
                                 "; a cycle needs past, which assumes a property in earlier cycles only");
            }
            if (state[next->second] == 0) visit(next->second);
        }
        path.pop_back();
        state[node] = 2;
    };
    for (std::size_t i = 0; i < obligations.size(); ++i)
        if (state[i] == 0) visit(i);
    for (std::size_t i = 0; i < obligations.size(); ++i) {
        const auto& obligation = obligations[i];
        for (const auto& past : obligation.past)
            if (!index.count(past.value))
                obligation_error(past, obligation.name.value, "past: unknown obligation '" + past.value + "'");
        for (const auto& use : obligation.uses) {
            const auto found = index.find(use.value);
            if (found == index.end())
                obligation_error(use, obligation.name.value, "use: unknown obligation '" + use.value + "'");
            if (found->second > i)
                obligation_error(use, obligation.name.value, "use: obligation '" + use.value +
                                 "' is declared later; use refers only to earlier obligations (spec 47 rule 3)");
            const auto& used = obligations[found->second];
            if (!obligation.for_each && !used.for_each && obligation.property && used.property &&
                obligation.property->value == used.property->value)
                obligation_error(use, obligation.name.value, "use: obligation '" + use.value +
                                 "' proves the same property " + used.property->value +
                                 ", which would assume the target");
        }
    }
}

template<class T>
std::optional<SourceLocation> written(const Setting<T>& setting) { return setting.source; }
template<class T>
std::optional<SourceLocation> written(const std::optional<Setting<T>>& setting) {
    return setting ? setting->source : std::nullopt;
}
template<class T>
std::optional<SourceLocation> written(const std::vector<Setting<T>>& settings) {
    return settings.empty() ? std::nullopt : settings.front().source;
}

// Spec 50 section 1: a BTOR2 or AIGER model is its task's only file, and the
// Verilog-only settings do not apply to it.
void check_model(const Task& task) {
    const auto model = std::find_if(task.files.begin(), task.files.end(),
                                    [](const auto& file) { return model_file(file.value); });
    if (model == task.files.end()) return;
    for (const auto& file : task.files)
        if (&file != &*model)
            throw Diagnostic{std::max(file.source->line, model->source->line),
                             "[files] a BTOR2 or AIGER model must be the only file of its task"};
    const auto unless_off = [](const Setting<ToolUse>& tool) {
        return tool.value == ToolUse::off ? std::nullopt : tool.source;
    };
    const std::pair<std::optional<SourceLocation>, std::string> rejected[] = {
        {written(task.top), "[design] top"}, {written(task.clock), "[design] clock"},
        {written(task.reset), "[design] reset"}, {written(task.includes), "[design] include"},
        {written(task.defines), "[design] define"}, {written(task.params), "[design] param"},
        {written(task.frontend), "[options] frontend"}, {written(task.rtl_mode), "[options] rtl-mode"},
        {written(task.seed), "[options] seed"},
        {written(task.undriven), "[options] undriven"},
        {written(task.undriven_overrides), "[options] undriven"},
        {written(task.clock_gate_contract), "[options] clock-gate-contract"},
        {unless_off(task.smart), "[options] smart " + std::string(spelling(task.smart.value))},
        {unless_off(task.veval), "[options] veval " + std::string(spelling(task.veval.value))},
        {unless_off(task.haggis), "[options] haggis " + std::string(spelling(task.haggis.value))},
        {task.mode.value == Mode::simulate ? task.mode.source : std::nullopt, "[options] mode simulate"},
        {task.mode.value == Mode::compose ? task.mode.source : std::nullopt, "[options] mode compose"}};
    for (const auto& [source, key] : rejected)
        if (source) throw Diagnostic{source->line, key + ": does not apply to BTOR2/AIGER input"};
}

// Spec 47 section 3: a compose task runs its file's obligations.
void check_compose(Task& task) {
    const auto& mode = task.mode.source;
    if (!task.goal) conflict(mode, {}, "mode compose requires goal NAME");
    if (task.smart.value != ToolUse::off)
        conflict(mode, task.smart.source, "mode compose requires smart off");
    if (task.veval.value != ToolUse::off)
        conflict(mode, task.veval.source, "mode compose requires veval off");
    if (task.haggis.value != ToolUse::off)
        conflict(mode, task.haggis.source, "mode compose requires haggis off");
    if (task.clock_gate_contract)
        conflict(mode, task.clock_gate_contract->source, "mode compose conflicts with clock-gate-contract");
    if (task.depth)
        conflict(mode, task.depth->source, "mode compose takes depth per obligation, not per task");
    if (!task.properties.empty())
        conflict(mode, task.properties.front().source, "mode compose takes property per obligation, not properties");
    if (task.obligations.empty()) conflict(mode, {}, "mode compose requires at least one [obligation NAME] section");
    // Rule 5: goal and property are exact full names; a wildcard would let a
    // different assertion stand in for the goal.
    const auto exact = [](const std::string& name) { return name.find_first_of("*?") == std::string::npos; };
    if (!exact(task.goal->value))
        throw Diagnostic{task.goal->source->line, "[options] goal " + task.goal->value +
                         ": expected an exact property name; wildcards are not allowed (spec 47 rule 5)"};
    for (auto& obligation : task.obligations) {
        const auto& name = obligation.name.value;
        if (!obligation.mode) obligation_error(obligation.name, name, "expected mode bmc, kind or pdr");
        if (!obligation.property) obligation_error(obligation.name, name, "expected property NAME");
        if (!exact(obligation.property->value))
            obligation_error(*obligation.property, name, "property " + obligation.property->value +
                             ": expected an exact property name; wildcards are not allowed (spec 47 rule 5)");
        const auto value = obligation.mode->value;
        if (value == Mode::pdr && obligation.depth)
            throw Diagnostic{obligation.depth->source->line, "[obligation " + name + "] depth requires mode bmc or kind"};
        if (value != Mode::pdr && !obligation.depth) obligation.depth = Setting<std::uint64_t>{20, {}};
        if (value == Mode::pdr && task.level.value == Level::word)
            throw Diagnostic{obligation.mode->source->line, "[obligation " + name +
                             "] mode pdr conflicts with the task's level word; expected mode bmc or kind"};
        if (value == Mode::kind && task.level.value == Level::bit)
            throw Diagnostic{obligation.mode->source->line, "[obligation " + name +
                             "] mode kind conflicts with the task's level bit; expected mode bmc or pdr"};
        // Rule 1: the clock and reset stay the chip's. Cut names are relative
        // to the top, or to each instance under for. As in EBMC E47, a pattern
        // is absolute only when its first component is literally the top's
        // name; "*.rst" is relative and names child-scope nets. EBMC checks the
        // resolved nets against the protected clock and reset again.
        if (!obligation.for_each)
            for (const auto& cut : obligation.cuts) {
                const auto prefix = task.top ? task.top->value + "." : std::string();
                const bool absolute = !prefix.empty() && cut.value.rfind(prefix, 0) == 0;
                const auto relative = absolute ? cut.value.substr(prefix.size()) : cut.value;
                for (const auto* signal : {task.reset ? &task.reset->value.signal : nullptr,
                                           task.clock ? &task.clock->value : nullptr})
                    if (signal && pattern_matches(relative, *signal))
                        obligation_error(cut, name, "cut '" + cut.value + "' frees the task's " +
                                         (task.reset && signal == &task.reset->value.signal ? "reset" : "clock") +
                                         " " + *signal + " (spec 47 rule 1)");
            }
    }
    check_uses(task.obligations);
}

// After merging, the same PATTERN may not appear twice (5.1.3).
void check_patterns(const std::vector<Setting<std::string>>& patterns) {
    std::set<std::string> seen;
    for (const auto& pattern : patterns) {
        if (!seen.insert(pattern.value).second)
            throw Diagnostic{pattern.source->line, "[options] properties: duplicate pattern '" + pattern.value + "'"};
    }
}

template<class Named>
void check_names(const std::vector<Setting<Named>>& entries, const char* key) {
    std::set<std::string> seen;
    for (const auto& entry : entries) {
        if (!seen.insert(entry.value.name).second)
            throw Diagnostic{entry.source->line, std::string("[design] duplicate ") + key + " '" + entry.value.name + "'"};
    }
}

void check_paths(Task& task) {
    if (task.files.empty()) {
        const auto name = task.name ? "task '" + task.name->value + "'" : "the default task";
        throw Diagnostic{{}, "[files] no source files for " + name};
    }
    const auto base = task.salt_file.parent_path();
    std::error_code ec;
    for (auto current = task.files.begin(); current != task.files.end(); ++current) {
        auto& path = current->value;
        path = (base / path).lexically_normal();
        if (path.string().find('\0') != std::string::npos || !fs::is_regular_file(path, ec) ||
            !std::ifstream(path, std::ios::binary))
            throw Diagnostic{current->source->line, "[files] expected a readable regular file at '" + path.string() + "'"};
        // equivalent also recognizes hard links. Keep the user's spelling in the task.
        for (auto previous = task.files.begin(); previous != current; ++previous) {
            if (fs::equivalent(previous->value, path, ec))
                throw Diagnostic{current->source->line, "[files] duplicate source file '" + path.string() + "'"};
            if (ec) throw Diagnostic{current->source->line, "[files] cannot compare source file '" + path.string() + "'"};
        }
    }
    for (auto& entry : task.includes) {
        entry.value = (base / entry.value).lexically_normal();
        if (entry.value.string().find('\0') != std::string::npos || !fs::is_directory(entry.value, ec))
            throw Diagnostic{entry.source->line, "[design] include: expected a directory at '" + entry.value.string() + "'"};
    }
}

void check_selection(const std::vector<Task>& named, const std::vector<std::string>& requested) {
    std::set<std::string> available;
    std::string list;
    for (const auto& task : named) {
        const auto& name = task.name->value;
        available.insert(name);
        if (!list.empty()) list += ", ";
        list += name;
    }
    for (const auto& name : requested) {
        if (!available.count(name)) {
            if (list.empty()) list = "(none; the default task is unnamed)";
            throw Diagnostic{{}, "unknown task '" + name + "'; available tasks: " + list};
        }
    }
}

} // namespace

Result prepare_tasks(const fs::path& salt_path, const std::vector<std::string>& requested_names, CliOptions cli) {
    try {
        const auto input = salt_path.string();
        if (input.size() < 5 || input.compare(input.size() - 5, 5, ".salt") != 0)
            throw Diagnostic{{}, "expected a task file ending in .salt"};
        const auto absolute = fs::absolute(salt_path).lexically_normal();
        auto document = detail::parse(salt_path, absolute);
        check_selection(document.named, requested_names);
        const std::set<std::string> selected(requested_names.begin(), requested_names.end());
        if (document.named.empty()) document.named.emplace_back();

        // Obligations belong to the file and need a compose task (spec 47).
        if (!document.obligations.empty() &&
            std::none_of(document.named.begin(), document.named.end(), [&](const Task& task) {
                return (task.mode.source ? task.mode.value : document.common.mode.value) == Mode::compose;
            }))
            throw Diagnostic{document.obligations.front().name.source->line,
                             "[obligation " + document.obligations.front().name.value +
                             "] obligations require a task with mode compose"};

        std::optional<std::uint64_t> default_threads;
        std::vector<Task> tasks;
        for (auto& task : document.named) {
            if (!selected.empty() && !selected.count(task.name->value)) continue;
            task.salt_file = absolute;
            merge(task, document.common);
            if (cli.multi_clock) task.multi_clock = {MultiClock::on, {}};
            if (cli.four_state) task.four_state = {true, {}};
            check_model(task);
            check_slang_options(task);
            if (task.mode.value == Mode::compose) {
                task.obligations = document.obligations;
                check_compose(task);
            } else if (task.goal) {
                conflict(task.goal->source, task.mode.source, "goal requires mode compose");
            }
            check_options(task);
            check_names(task.defines, "define");
            check_names(task.params, "param");
            check_patterns(task.properties);
            check_paths(task);
            if (!task.thread.source) {
                if (!default_threads) default_threads = available_cpus();
                task.thread.value = *default_threads;
            }
            tasks.push_back(std::move(task));
        }
        return tasks;
    } catch (const Diagnostic& error) {
        return FrontError{salt_path, error.line, error.message};
    } catch (const fs::filesystem_error& error) {
        return FrontError{salt_path, {}, "cannot resolve task file '" + salt_path.string() + "': " + error.code().message()};
    }
}

} // namespace crisp::front
