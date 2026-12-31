#pragma once

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace crisp::front {

struct SourceLocation {
    std::filesystem::path file;
    std::size_t line;
};

template<class T>
struct Setting {
    T value;
    std::optional<SourceLocation> source;
};

enum class Mode { automatic, bdd, bmc, kind, pdr, compose, simulate };
enum class Level { automatic, word, bit };
enum class ToolUse { on, off, only };
enum class Undriven { seq, constant, error };
enum class RtlMode { strict, relaxed };
enum class Frontend { native, slang };
enum class MultiClock { automatic, on, off };
enum class Polarity { low, high };

std::string_view spelling(Mode);
std::string_view spelling(Level);
std::string_view spelling(ToolUse);
std::string_view spelling(Undriven);
std::string_view spelling(RtlMode);
std::string_view spelling(Frontend);
std::string_view spelling(MultiClock);

struct Reset {
    std::string signal;
    Polarity polarity;
};
struct ClockGateContract {
    std::filesystem::path file;
    bool start_reset;
};
struct Define {
    std::string name;
    std::optional<std::string> value;
};
struct Parameter {
    std::string name;
    std::string value;
};

// One [obligation NAME] section of a composed proof (spec 47). Every
// obligation runs on its task's design; it cannot override top, param,
// define or reset (rule 1).
struct Obligation {
    Setting<std::string> name; // source: the section header
    std::optional<Setting<Mode>> mode;
    std::optional<Setting<std::uint64_t>> depth;
    std::optional<Setting<std::string>> property;
    std::vector<Setting<std::string>> cuts, uses;
    std::vector<Setting<std::string>> past; // assumed in all earlier cycles only; may be circular
    std::optional<Setting<std::string>> for_each;
};

struct UndrivenOverride {
    std::string signal;
    Undriven mode;
};

struct Task {
    std::optional<Setting<std::string>> name;
    std::filesystem::path salt_file;
    std::vector<Setting<std::filesystem::path>> files;
    std::optional<Setting<std::string>> top, clock;
    std::optional<Setting<Reset>> reset;
    std::vector<Setting<std::filesystem::path>> includes;
    std::vector<Setting<Define>> defines;
    std::vector<Setting<Parameter>> params;
    Setting<Mode> mode{Mode::automatic, {}};
    Setting<Level> level{Level::automatic, {}};
    // Plugins run only when written (spec 25, 1.9; spec 1 table).
    Setting<ToolUse> smart{ToolUse::off, {}}, veval{ToolUse::off, {}}, haggis{ToolUse::off, {}};
    Setting<Undriven> undriven{Undriven::seq, {}};
    std::vector<Setting<UndrivenOverride>> undriven_overrides;
    // Strict uses slang-strict, or standalone slang before native EBMC.
    Setting<RtlMode> rtl_mode{RtlMode::relaxed, {}};
    Setting<Frontend> frontend{Frontend::slang, {}};
    Setting<MultiClock> multi_clock{MultiClock::automatic, {}};
    Setting<bool> four_state{false, {}};
    // Write a certificate of each verdict and have the verified checker vmc-check decide it.
    Setting<bool> certify{false, {}};
    std::optional<Setting<ClockGateContract>> clock_gate_contract;
    std::optional<Setting<std::uint64_t>> depth;
    // [options] properties PATTERN, merged in file order; empty selects all assertions.
    std::vector<Setting<std::string>> properties;
    Setting<std::uint64_t> seed{1, {}};
    Setting<std::uint64_t> thread{0, {}}, timeout_seconds{60, {}};
    std::optional<Setting<std::uint64_t>> ram_mib;
    // mode compose (spec 47): the goal property and the file's obligations, in file order.
    std::optional<Setting<std::string>> goal;
    std::vector<Obligation> obligations;
};

// The wildcards of properties PATTERN (spec 20): '*' matches any characters
// except '.', '**' any characters, '?' one character except '.'.
bool pattern_matches(std::string_view pattern, std::string_view name);

// True when value is valid UTF-8, contains no control whitespace or NUL, and
// parses as a single SALT token equal to value (keeping the single space that
// terminates a SystemVerilog escaped identifier before '.', '[' or '::').
bool single_token(std::string_view value);

struct FrontError {
    std::filesystem::path file;
    std::optional<std::size_t> line;
    std::string message;
};

// Spec 50: a BTOR2 or AIGER model (.btor, .btor2, .aig or .aag). A model task
// has exactly one such file, which EBMC reads by its extension as its CLI does.
bool model_file(const std::filesystem::path&);
bool model_task(const Task&);
// Schedule 2.23: CBMC's SMT2 output writes a constant array with a forall, which
// Yices rejects. A level word bmc or kind task on a BTOR2 model that initializes
// an array state with an element therefore runs on EBMC's SAT backend (MiniSAT).
bool sat_backend(const Task&);

struct CliOptions {
    bool multi_clock = false, four_state = false;
};

using Result = std::variant<std::vector<Task>, FrontError>;
Result prepare_tasks(const std::filesystem::path& salt_path,
                     const std::vector<std::string>& requested_names = {},
                     CliOptions cli = {});

} // namespace crisp::front
