#include "front/front.hpp"

#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <thread>

using namespace crisp::front;
namespace fs = std::filesystem;

namespace {

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

void write(const fs::path& file, const std::string& contents) {
    std::ofstream out(file, std::ios::binary);
    out << contents;
    out.close();
    require(bool(out), "could not write test input " + file.string());
}

std::vector<Task> ready(const fs::path& file, const std::vector<std::string>& names = {}) {
    auto result = prepare_tasks(file, names);
    if (const auto* error = std::get_if<FrontError>(&result))
        throw std::runtime_error(file.string() + ": " + error->message);
    return std::get<std::vector<Task>>(std::move(result));
}

void error_at(const fs::path& file, const std::vector<std::string>& names,
              std::optional<std::size_t> line, const std::string& mention) {
    auto result = prepare_tasks(file, names);
    const auto* error = std::get_if<FrontError>(&result);
    require(error && error->file == file && error->line == line &&
            error->message.find(mention) != std::string::npos, "wrong diagnostic for " + file.string());
}

template<class T>
void origin(const Setting<T>& field, const fs::path& salt, std::size_t line) {
    require(field.source && field.source->file == salt && field.source->line == line,
            "wrong source, expected " + salt.string() + ":" + std::to_string(line));
}

struct FifoLines {
    std::size_t first_name, second_name, thread, ram, timeout, mode, smart, veval;
    std::size_t first_file, second_file, top, clock, reset;
};

// 9.1, 9.4, 9.12 use the same complete task-data oracle.
void check_fifo(const fs::path& file, std::uint64_t cpus, const FifoLines& ln) {
    const auto tasks = ready(file);
    require(tasks.size() == 2, "fifo task count");
    const auto salt = fs::absolute(file).lexically_normal();
    for (const auto& task : tasks) {
        require(task.salt_file == salt && task.files.size() == 2, "fifo paths");
        require(task.files[0].value == salt.parent_path() / "rtl/fifo.sv", "first source file");
        require(task.files[1].value == salt.parent_path() / "props/fifo_props.sv", "second source file");
        origin(task.files[0], salt, ln.first_file);
        origin(task.files[1], salt, ln.second_file);
        require(task.top.value().value == "fifo" && task.clock.value().value == "clk", "fifo design");
        require(task.reset.value().value.signal == "rst_n" &&
                task.reset->value.polarity == Polarity::low, "fifo reset");
        origin(*task.top, salt, ln.top);
        origin(*task.clock, salt, ln.clock);
        origin(*task.reset, salt, ln.reset);
        require(task.includes.empty() && task.defines.empty() && task.params.empty(), "fifo design lists");
        require(task.level.value == Level::automatic && !task.level.source && !task.depth, "fifo level/depth");
        require(task.undriven.value == Undriven::seq && !task.undriven.source, "default undriven policy");
    }
    const auto& first = tasks[0];
    require(first.name.value().value == "task1", "first task name");
    origin(*first.name, salt, ln.first_name);
    require(first.mode.value == Mode::bdd && first.smart.value == ToolUse::on &&
            first.veval.value == ToolUse::off, "task1 options");
    origin(first.mode, salt, ln.mode);
    origin(first.smart, salt, ln.smart);
    origin(first.veval, salt, ln.veval);
    require(first.thread.value == 16 && first.ram_mib.value().value == 32768 &&
            first.timeout_seconds.value == 600, "task1 resources");
    origin(first.thread, salt, ln.thread);
    origin(*first.ram_mib, salt, ln.ram);
    origin(first.timeout_seconds, salt, ln.timeout);

    const auto& second = tasks[1];
    require(second.name.value().value == "task2", "second task name");
    origin(*second.name, salt, ln.second_name);
    require(second.mode.value == Mode::automatic && !second.mode.source &&
            second.smart.value == ToolUse::off && !second.smart.source &&
            second.veval.value == ToolUse::off && !second.veval.source &&
            second.haggis.value == ToolUse::off && !second.haggis.source, "task2 default options");
    require(second.thread.value == cpus && !second.thread.source && !second.ram_mib &&
            second.timeout_seconds.value == 60 && !second.timeout_seconds.source, "task2 default resources");
}

void positive_cases(const fs::path& dir, std::uint64_t cpus) {
    const auto fifo = dir / "fifo.salt";
    const FifoLines block{5, 6, 10, 11, 12, 16, 17, 18, 21, 22, 25, 26, 27};
    check_fifo(fifo, cpus, block);
    const auto selected = ready(fifo, {"task2"});
    require(selected.size() == 1 && selected.front().name.value().value == "task2", "9.2 selection");

    const std::string tasks = "[tasks]\ntask1\ntask2\n";
    const std::string files = "[files]\nrtl/fifo.sv\n";
    const auto input = dir / "settings.salt";
    write(input, tasks + "[resource]\ntask1:thread 16\ntask1: ram 32\ntask1:timeout 600\n"
          "[options]\ntask1:mode bdd\ntask1: smart on\ntask1:veval off\n" + files +
          "props/fifo_props.sv\n[design]\ntop fifo\nclock clk\nreset rst_n low\n");
    check_fifo(input, cpus, {2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 18});

    write(input, files + "[options]\nmalt on\n");
    require(ready(input).at(0).smart.value == ToolUse::on, "malt aliases smart");

    write(input, tasks + "[resource]\ntask1:\nthread 4\n--\ntimeout 30\n" + files);
    auto pair = ready(input);
    require(pair.size() == 2 && pair[0].thread.value == 4 && pair[1].thread.value == cpus &&
            pair[0].timeout_seconds.value == 30 && pair[1].timeout_seconds.value == 30, "9.5 block terminator");
    write(input, tasks + "[resource]\ntask1:\nthread 4\n" + files);
    pair = ready(input);
    require(pair.size() == 2 && pair[0].files.size() == 1 && pair[1].files.size() == 1 &&
            pair[0].files[0].value == pair[1].files[0].value, "9.5 section ends block");

    for (const auto* settings : {"timeout 100\ntask1: timeout 5\n", "task1: timeout 5\ntimeout 100\n"}) {
        write(input, tasks + "[resource]\n" + settings + files);
        pair = ready(input);
        require(pair.size() == 2 && pair[0].timeout_seconds.value == 5 &&
                pair[1].timeout_seconds.value == 100, "9.6 scope priority");
    }
    const auto salt = fs::absolute(input).lexically_normal();
    const auto check_undriven = [&](const std::string& settings, std::size_t task_line, std::size_t common_line) {
        write(input, tasks + "[options]\n" + settings + files);
        const auto pair = ready(input);
        require(pair.size() == 2 && pair[0].undriven.value == Undriven::error &&
                pair[1].undriven.value == Undriven::constant, "task overrides the common undriven policy");
        origin(pair[0].undriven, salt, task_line);
        origin(pair[1].undriven, salt, common_line);
    };
    check_undriven("undriven const\ntask1: undriven error\n", 6, 5);
    check_undriven("task1: undriven error\nundriven const\n", 5, 6);
    check_undriven("task1:\nundriven error\n--\nundriven const\n", 6, 8);

    write(input, tasks + files + "[options]\nhaggis on\ntask1: haggis off\nveval on\n");
    const auto plugins = ready(input);
    require(plugins[0].haggis.value == ToolUse::off && plugins[1].haggis.value == ToolUse::on &&
            plugins[1].veval.value == ToolUse::on, "inherit and override haggis alongside veval");
    origin(plugins[0].haggis, salt, 8);
    origin(plugins[1].haggis, salt, 7);
    for (const auto* option : {"certify on", "veval on"}) {
        write(input, tasks + files + "[options]\nhaggis on\ntask1: haggis only\nproperties fifo.p\n" + option + "\n");
        pair = ready(input);
        require(pair[0].haggis.value == ToolUse::only && pair[1].haggis.value == ToolUse::on, option);
    }

    write(input, tasks + files + "[options]\nmode simulate\ntask1: depth 9\ntask1: seed 42\n");
    pair = ready(input);
    require(pair[0].mode.value == Mode::simulate && pair[0].depth->value == 9 && pair[1].depth->value == 256,
            "simulate accepts a cycle count and defaults to 256");
    require(pair[0].seed.value == 42 && pair[1].seed.value == 1 && !pair[1].seed.source, "simulation seeds");
    origin(pair[0].seed, salt, 9);
    write(input, tasks + files + "[options]\nhaggis only\nseed 2147483640\n");
    require(ready(input).at(0).seed.value == 2147483640, "Haggis inherits the largest valid seed");
    // veval only checks each landing with mode, level, depth and properties (spec 25).
    write(input, files + "[options]\nveval only\nmode bmc\nlevel word\ndepth 5\nproperties top.*\n");
    require(ready(input).at(0).veval.value == ToolUse::only, "veval only takes mode, level, depth and properties");

    // rtl-mode defaults to relaxed; a task's own setting wins.
    write(input, tasks + files);
    pair = ready(input);
    require(pair.size() == 2 && pair[0].rtl_mode.value == RtlMode::relaxed && !pair[0].rtl_mode.source,
            "rtl-mode defaults to relaxed");
    write(input, tasks + "[options]\nrtl-mode relaxed\ntask1: rtl-mode strict\n" + files);
    pair = ready(input);
    require(pair.size() == 2 && pair[0].rtl_mode.value == RtlMode::strict &&
            pair[1].rtl_mode.value == RtlMode::relaxed, "task overrides the common rtl-mode");
    origin(pair[0].rtl_mode, salt, 6);
    origin(pair[1].rtl_mode, salt, 5);

    write(input, tasks + files);
    pair = ready(input);
    require(pair[0].frontend.value == Frontend::slang && !pair[0].frontend.source,
            "the frontend defaults to slang");
    require(pair[0].multi_clock.value == MultiClock::automatic && !pair[0].multi_clock.source,
            "multi-clock defaults to auto");
    write(input, tasks + "[options]\nmulti-clock off\ntask1: multi-clock auto\n" + files);
    pair = ready(input);
    require(pair[0].multi_clock.value == MultiClock::automatic && pair[1].multi_clock.value == MultiClock::off,
            "explicit auto overrides a common off");
    origin(pair[0].multi_clock, salt, 6);
    origin(pair[1].multi_clock, salt, 5);

    write(input, tasks + "[options]\nfrontend slang\ntask1: frontend native\n" + files);
    pair = ready(input);
    require(pair[0].frontend.value == Frontend::native && pair[1].frontend.value == Frontend::slang &&
            spelling(pair[1].frontend.value) == "slang",
            "frontend slang is accepted and overridable");
    origin(pair[0].frontend, salt, 6);
    origin(pair[1].frontend, salt, 5);

    write(input, "[files]\nrtl/fifo.sv\n[options]\nfrontend slang\nundriven const fifo.en\n");
    const auto slang_override = ready(input);
    require(slang_override.size() == 1 && slang_override[0].frontend.value == Frontend::slang &&
            slang_override[0].undriven_overrides.size() == 1,
            "frontend slang accepts per-signal undriven overrides");

    write(input, tasks + "[options]\nfrontend slang\nclock-gate-contract ./base.contract start-reset\n"
          "task1: clock-gate-contract task.contract\n" + files);
    pair = ready(input);
    const auto& first_contract = pair[0].clock_gate_contract.value();
    const auto& second_contract = pair[1].clock_gate_contract.value();
    require(first_contract.value.file == "task.contract" && !first_contract.value.start_reset &&
            second_contract.value.file == "./base.contract" && second_contract.value.start_reset,
            "a task can override the common contract and its start-reset setting");
    origin(first_contract, salt, 7);
    origin(second_contract, salt, 6);

    // properties PATTERN: the entries for all tasks and for one task merge in file order (5.1.3).
    const auto check_properties = [&](const std::string& settings, const std::vector<std::string>& first,
                                      const std::vector<std::size_t>& first_lines, std::size_t common_line) {
        write(input, tasks + "[options]\n" + settings + files);
        const auto pair = ready(input);
        require(pair.size() == 2 && pair[0].properties.size() == first.size() &&
                pair[1].properties.size() == 1 && pair[1].properties[0].value == "top.*", "properties merge");
        for (std::size_t i = 0; i < first.size(); ++i) {
            require(pair[0].properties[i].value == first[i], "properties merge order");
            origin(pair[0].properties[i], salt, first_lines[i]);
        }
        origin(pair[1].properties[0], salt, common_line);
    };
    check_properties("properties top.*\ntask1: properties top.u_dut.**\n", {"top.*", "top.u_dut.**"}, {5, 6}, 5);
    check_properties("task1: properties top.u_dut.**\nproperties top.*\n", {"top.u_dut.**", "top.*"}, {5, 6}, 6);
    write(input, files);
    require(ready(input).at(0).properties.empty(), "no properties selects all assertions");

    write(input, files);
    const auto unnamed = ready(input);
    require(unnamed.size() == 1 && !unnamed[0].name, "9.7 unnamed task");
    write(input, files + "[resource]\nram 512M\ntimeout 10m\n");
    auto units = ready(input).at(0);
    require(units.ram_mib.value().value == 512 && units.timeout_seconds.value == 600, "9.8 MiB/minutes");
    write(input, files + "[resource]\nram 2G\ntimeout 2h\n");
    units = ready(input).at(0);
    require(units.ram_mib.value().value == 2048 && units.timeout_seconds.value == 7200, "9.8 GiB/hours");

    const auto missing = dir / "missing-sources.salt";
    write(missing, tasks + "[files]\ntask1: rtl/fifo.sv\n");
    error_at(missing, {"task2"}, {}, "task2");
    check_fifo(dir / "fifo-crlf.salt", cpus, block);
}

// Spec 47: obligations are file-level and run in file order on every compose task.
void compose_cases(const fs::path& dir) {
    const auto input = dir / "compose.salt";
    write(input, "[tasks]\nplain\njoined\n[files]\nrtl/fifo.sv\n[design]\ntop fifo\nreset rst_n low\n[options]\n"
          "plain: mode kind\njoined: mode compose\njoined: goal fifo.p_goal\n"
          "[obligation inv]\nmode kind\ndepth 4\nproperty fifo.p_inv\n"
          "[obligation lanes]\nmode pdr\nfor u_lane[*]\ncut x y\ncut z\nproperty p_lane\n"
          "[obligation close]\nmode bmc\nuse inv\nuse lanes\nproperty fifo.p_goal\n");
    const auto tasks = ready(input);
    require(tasks.size() == 2 && tasks[0].obligations.empty() && !tasks[0].goal, "a plain task ignores obligations");
    const auto& joined = tasks[1];
    require(joined.mode.value == Mode::compose && joined.goal && joined.goal->value == "fifo.p_goal", "compose goal");
    const auto& o = joined.obligations;
    require(o.size() == 3 && o[0].name.value == "inv" && o[1].name.value == "lanes" && o[2].name.value == "close",
            "obligations keep file order");
    require(o[0].mode->value == Mode::kind && o[0].depth->value == 4 && o[0].property->value == "fifo.p_inv",
            "obligation inv");
    require(o[1].mode->value == Mode::pdr && !o[1].depth && o[1].for_each->value == "u_lane[*]" &&
            o[1].cuts.size() == 3 && o[1].cuts[2].value == "z", "obligation lanes");
    require(o[2].mode->value == Mode::bmc && o[2].depth->value == 20 && o[2].uses.size() == 2 &&
            o[2].uses[1].value == "lanes", "obligation close takes the default depth");
    const auto salt = fs::absolute(input).lexically_normal();
    origin(o[1].name, salt, 17);
    origin(o[1].cuts[2], salt, 21);

    // EBMC E47: a pattern is absolute only with a literal "top." prefix, so
    // "*.rst_n" names child-scope nets, not the task's reset (case 58 rejects
    // "fifo.rst_*"). EBMC checks the resolved nets against the reset again.
    write(input, "[files]\nrtl/fifo.sv\n[design]\ntop fifo\nclock clk\nreset rst_n low\n[options]\nmode compose\n"
          "goal fifo.p\n[obligation a]\nmode kind\ncut *.rst_n *.clk\nproperty fifo.p\n");
    require(ready(input).at(0).obligations.at(0).cuts.size() == 2, "relative cuts of child-scope clock and reset nets");

    // SystemVerilog escaped identifiers keep their terminating space before '.', '[' or '::'.
    write(input, "[files]\nrtl/fifo.sv\n[design]\ntop fifo\n[options]\nmode compose\n"
          "goal fifo.\\gen[0].u .p_goal\n"
          "[obligation a]\nmode kind\ndepth 2\n"
          "for u_dut.\\u.dst .*\n"
          "cut u_dut.\\gen[0].u .sig u_dut.\\a[0] .\\b[1] .sig\n"
          "cut \\u.a .out top.\\arr.u [0].out\n"
          "property fifo.\\gen[0].u .p_goal\n");
    const auto esc = ready(input).at(0);
    require(esc.goal->value == "fifo.\\gen[0].u .p_goal", "escaped goal");
    const auto& eo = esc.obligations.at(0);
    require(eo.for_each->value == "u_dut.\\u.dst .*", "escaped for pattern");
    require(eo.property->value == "fifo.\\gen[0].u .p_goal", "escaped obligation property");
    require(eo.cuts.size() == 4 &&
            eo.cuts[0].value == "u_dut.\\gen[0].u .sig" &&
            eo.cuts[1].value == "u_dut.\\a[0] .\\b[1] .sig" &&
            eo.cuts[2].value == "\\u.a .out" &&
            eo.cuts[3].value == "top.\\arr.u [0].out", "escaped cuts");

    write(input, "[files]\nrtl/fifo.sv\n[options]\nproperties fifo.\\u.dst .*\n"
          "undriven const fifo.\\u.dst .floating\n");
    const auto esc_opts = ready(input).at(0);
    require(esc_opts.properties.size() == 1 && esc_opts.properties[0].value == "fifo.\\u.dst .*", "escaped properties");
    require(esc_opts.undriven_overrides.size() == 1 &&
            esc_opts.undriven_overrides[0].value.signal == "fifo.\\u.dst .floating", "escaped undriven override");

    require(single_token("u_dut.\\gen[0].u .sig"), "single_token accepts escaped path");
    require(single_token("u_dut.\\a[0] .\\b[1] .sig"), "single_token accepts chained escaped path");
    require(single_token("top.\\arr.u [0].sig"), "single_token accepts escaped array");
    require(single_token("\\pkg.a ::sig"), "single_token accepts escaped package scope");
    require(!single_token(""), "single_token rejects empty");
    require(!single_token("u_dut.a u_dut.b"), "single_token rejects unescaped space");
    require(!single_token(" u_dut.\\u.a .x"), "single_token rejects leading space");
    require(!single_token("u_dut.\\u.a .x "), "single_token rejects trailing space");
    require(!single_token("u_dut.\\u.a \t.x"), "single_token rejects tab");
    require(!single_token("u_dut.\\u.a \n.x"), "single_token rejects newline");
    require(!single_token("u_dut.\\ .x"), "single_token rejects empty escaped identifier");
    require(!single_token("u_dut.\\u.a  .x"), "single_token rejects double space");
    require(!single_token("u_dut.a\\b .x"), "single_token rejects mid-component backslash");
}

// Each 9.9 input is a separate file shared by the API and CLI tests.
#define SLANG_BMC "[options]\nfrontend slang\nmode bmc\ndepth 4\n"
#define MODEL "[files]\nm.btor2\n"
#define COMPOSE "[files]\nrtl/fifo.sv\n[design]\ntop fifo\nclock clk\nreset rst_n low\n[options]\nmode compose\ngoal fifo.p\n"
struct InvalidCase {
    const char* filename;
    const char* input;
    std::size_t line;
    const char* mention;
};
const InvalidCase invalid[] = {
    {"01-section", "[engines]\n", 1, "engines"},
    {"02-repeat-section", "[files]\nrtl/fifo.sv\n[files]\n", 3, "files"},
    {"03-key", "[options]\nother on\n", 2, "other"},
    {"04-mode", "[options]\nmode bddd\n", 2, "auto, bdd, bmc, kind, pdr"},
    {"05-level", "[files]\nrtl/fifo.sv\n[options]\nmode bdd\nlevel word\n", 5, "level"},
    {"06-only", "[files]\nrtl/fifo.sv\n[options]\nsmart only\nveval only\n", 5, "only"},
    {"07-depth", "[files]\nrtl/fifo.sv\n[options]\nmode bdd\ndepth 10\n", 5, "depth"},
    {"08-unknown-task", "[tasks]\ntask1\n[options]\ntask2:mode bdd\n", 4, "task2"},
    {"09-negated-task", "[tasks]\ntask1\n[options]\n~task1: mode bdd\n", 4, "~task1"},
    {"10-repeat-key", "[resource]\ntimeout 30\ntimeout 60\n", 3, "timeout"},
    {"11-missing-file", "[files]\nabsent.sv\n", 2, "absent.sv"},
    {"12-extension", "[files]\nexists.txt\n", 2, ".sv"},
    {"13-polarity", "[design]\nreset rst_n\n", 2, "reset"},
    {"14-no-tasks", "[options]\ntask1:\nmode bdd\n", 2, "task1"},
    {"15-separator", "[files]\n--\n", 2, "--"},
    {"16-empty-tasks", "[files]\nrtl/fifo.sv\n[tasks]\n", 3, "tasks"},
    {"17-preamble", "top fifo\n[files]\nrtl/fifo.sv\n", 1, "section"},
    {"18-undriven", "[options]\nundriven unknown\n", 2, "expected seq, const, error"},
    {"19-undriven-duplicate", "[options]\nundriven seq\nundriven const\n", 3, "duplicate setting"},
    {"20-undriven-missing", "[options]\nundriven\n", 2, "expected one value"},
    {"21-undriven-extra", "[options]\nundriven seq top.net extra\n", 2, "expected one value"},
    {"22-properties-missing", "[options]\nproperties\n", 2, "properties: expected one PATTERN"},
    {"23-properties-extra", "[options]\nproperties top.* top.**\n", 2, "properties: expected one PATTERN"},
    {"24-properties-duplicate", "[tasks]\ntask1\n[files]\nrtl/fifo.sv\n[options]\nproperties top.*\ntask1: properties top.*\n",
     7, "duplicate pattern 'top.*'"},
    {"25-properties-smart-only", "[files]\nrtl/fifo.sv\n[options]\nproperties top.*\nsmart only\n", 5,
     "smart only requires properties to be omitted"},
    {"27-level-word-default-mode", "[files]\nrtl/fifo.sv\n[options]\nlevel word\n", 4,
     "mode auto conflicts with level word"},
    {"28-level-word-mode-auto", "[files]\nrtl/fifo.sv\n[options]\nlevel word\nmode auto\n", 5,
     "mode auto conflicts with level word"},
    {"29-rtl-mode-value", "[options]\nrtl-mode loose\n", 2, "strict, relaxed"},
    {"30-rtl-mode-missing", "[options]\nrtl-mode\n", 2, "rtl-mode"},
    {"31-rtl-mode-duplicate", "[options]\nrtl-mode strict\nrtl-mode relaxed\n", 3, "duplicate setting"},
    // Spec 47: mode compose and [obligation NAME]. COMPOSE ends on line 9.
    {"32-compose-cycle", COMPOSE "[obligation a]\nmode kind\nuse b\nproperty fifo.p\n"
     "[obligation b]\nmode kind\nuse a\nproperty fifo.q\n", 16, "use cycle: a -> b -> a"},
    {"33-compose-self-use", COMPOSE "[obligation a]\nmode kind\nuse a\nproperty fifo.p\n", 12, "use cycle: a -> a"},
    {"34-compose-unknown-use", COMPOSE "[obligation a]\nmode kind\nuse z\nproperty fifo.p\n", 12,
     "unknown obligation 'z'"},
    {"35-compose-forward-use", COMPOSE "[obligation a]\nmode kind\nuse b\nproperty fifo.p\n"
     "[obligation b]\nmode kind\nproperty fifo.q\n", 12, "use: obligation 'b' is declared later"},
    {"36-compose-override-top", COMPOSE "[obligation a]\ntop other\n", 11, "cannot override top"},
    {"37-compose-override-param", COMPOSE "[obligation a]\nparam W 4\n", 11, "cannot override param"},
    {"38-compose-override-define", COMPOSE "[obligation a]\ndefine X\n", 11, "cannot override define"},
    {"39-compose-override-reset", COMPOSE "[obligation a]\nreset rst high\n", 11, "cannot override reset"},
    {"40-compose-duplicate", COMPOSE "[obligation a]\nmode kind\nproperty fifo.p\n[obligation a]\n", 13,
     "duplicate obligation 'a'"},
    {"41-compose-no-property", COMPOSE "[obligation a]\nmode kind\n", 10, "expected property NAME"},
    {"42-compose-no-goal", "[files]\nrtl/fifo.sv\n[options]\nmode compose\n[obligation a]\nmode kind\nproperty fifo.p\n",
     4, "mode compose requires goal NAME"},
    {"43-goal-without-compose", "[files]\nrtl/fifo.sv\n[options]\nmode kind\ngoal fifo.p\n", 5,
     "goal requires mode compose"},
    {"44-obligation-without-compose", "[files]\nrtl/fifo.sv\n[obligation a]\nmode kind\nproperty fifo.p\n", 3,
     "obligations require a task with mode compose"},
    {"45-compose-cut-reset", COMPOSE "[obligation a]\nmode kind\ncut u_x.y rst_n\nproperty fifo.p\n", 12,
     "cut 'rst_n' frees the task's reset rst_n"},
    {"46-compose-cut-clock", COMPOSE "[obligation a]\nmode kind\ncut cl*\nproperty fifo.p\n", 12,
     "cut 'cl*' frees the task's clock clk"},
    {"47-compose-for-twice", COMPOSE "[obligation a]\nfor u*\nfor v*\n", 12, "duplicate setting"},
    {"48-compose-selector", "[tasks]\nt\n[files]\nrtl/fifo.sv\n[options]\nmode compose\ngoal fifo.p\n"
     "[obligation a]\nt: mode kind\n", 9, "task selectors are not allowed"},
    {"49-compose-obligation-mode", COMPOSE "[obligation a]\nmode auto\n", 11, "expected bmc, kind, pdr"},
    {"50-compose-same-property", COMPOSE "[obligation a]\nmode kind\nproperty fifo.p\n"
     "[obligation b]\nmode kind\nuse a\nproperty fifo.p\n", 15, "proves the same property fifo.p"},
    {"51-compose-pdr-depth", COMPOSE "[obligation a]\nmode pdr\ndepth 3\nproperty fifo.p\n", 12,
     "depth requires mode bmc or kind"},
    {"52-compose-no-obligation", COMPOSE, 8, "requires at least one [obligation NAME] section"},
    {"53-obligation-header", "[obligation]\n", 1, "expected [obligation NAME]"},
    {"54-compose-task-depth", COMPOSE "depth 4\n[obligation a]\nmode kind\nproperty fifo.p\n", 10,
     "mode compose takes depth per obligation"},
    {"55-compose-unknown-key", COMPOSE "[obligation a]\nlevel word\n", 11,
     "unknown key; expected mode, depth, property, cut, use, past, for"},
    {"56-compose-goal-wildcard", "[files]\nrtl/fifo.sv\n[options]\nmode compose\ngoal fifo.p_go?\n"
     "[obligation a]\nmode kind\nproperty fifo.p_goal\n", 5, "goal fifo.p_go?: expected an exact property name"},
    {"57-compose-property-wildcard", COMPOSE "[obligation a]\nmode kind\nproperty fifo.*\n", 12,
     "property fifo.*: expected an exact property name"},
    {"58-compose-cut-reset-absolute", COMPOSE "[obligation a]\nmode kind\ncut fifo.rst_*\nproperty fifo.p\n", 12,
     "cut 'fifo.rst_*' frees the task's reset rst_n"},
    {"59-compose-contract", "[files]\nrtl/fifo.sv\n[options]\nmode compose\ngoal fifo.p\nfrontend slang\n"
     "clock-gate-contract c.txt\n[obligation a]\nmode kind\nproperty fifo.p\n", 7,
     "mode compose conflicts with clock-gate-contract"},
    // Spec 50: a BTOR2 or AIGER model is its task's only file; Verilog-only keys do not apply.
    {"60-model-mixed", "[files]\nrtl/fifo.sv\nm.btor2\n", 3, "a BTOR2 or AIGER model must be the only file"},
    {"61-model-two", "[files]\nm.btor2\nm.aag\n", 3, "a BTOR2 or AIGER model must be the only file"},
    {"62-model-top", MODEL "[design]\ntop t\n", 4, "[design] top: does not apply to BTOR2/AIGER input"},
    {"63-model-clock", MODEL "[design]\nclock clk\n", 4, "[design] clock: does not apply"},
    {"64-model-reset", MODEL "[design]\nreset rst high\n", 4, "[design] reset: does not apply"},
    {"65-model-include", MODEL "[design]\ninclude rtl\n", 4, "[design] include: does not apply"},
    {"66-model-define", MODEL "[design]\ndefine X\n", 4, "[design] define: does not apply"},
    {"67-model-param", MODEL "[design]\nparam W 4\n", 4, "[design] param: does not apply"},
    {"68-model-frontend", MODEL "[options]\nfrontend native\n", 4, "[options] frontend: does not apply"},
    {"68b-model-frontend-slang", MODEL "[options]\nfrontend slang\n", 4, "[options] frontend: does not apply"},
    {"69-model-rtl-mode", MODEL "[options]\nrtl-mode relaxed\n", 4, "[options] rtl-mode: does not apply"},
    {"70-model-undriven", MODEL "[options]\nundriven const\n", 4, "[options] undriven: does not apply"},
    {"71-model-contract", MODEL "[options]\nclock-gate-contract c.txt\n", 4,
     "[options] clock-gate-contract: does not apply"},
    {"72-model-smart", MODEL "[options]\nsmart on\n", 4, "[options] smart on: does not apply"},
    {"73-model-veval", MODEL "[options]\nveval only\n", 4, "[options] veval only: does not apply"},
    {"seed-zero", "[options]\nmode simulate\nseed 0\n", 3, "positive decimal integer"},
    {"seed-invalid", "[options]\nmode simulate\nseed 1x\n", 3, "positive decimal integer"},
    {"seed-large", "[options]\nmode simulate\nseed 2147483641\n", 3, "at most 2147483640"},
    {"seed-duplicate", "[options]\nmode simulate\nseed 1\nseed 2\n", 4, "duplicate setting"},
    {"seed-mode", "[options]\nmode bmc\nseed 1\n", 3, "seed requires mode simulate"},
    {"seed-model", MODEL "[options]\nseed 1\n", 4, "seed: does not apply"},
    {"simulate-model", MODEL "[options]\nmode simulate\n", 4, "mode simulate: does not apply"},
    {"simulate-cert", "[options]\nmode simulate\ncertify on\n", 3, "mode simulate requires certify off"},
    {"74-model-compose", MODEL "[options]\nmode compose\ngoal bad\n", 4, "[options] mode compose: does not apply"},
    {"75-level-bit-mode-kind", "[files]\nrtl/fifo.sv\n[options]\nmode kind\ndepth 3\nlevel bit\n", 6,
     "mode kind conflicts with level bit"},
    {"76-compose-kind-level-bit", COMPOSE "level bit\n[obligation a]\nmode kind\nproperty fifo.p\n", 12,
     "mode kind conflicts with the task's level bit"},
    {"77-frontend", "[options]\nfrontend wrong\n", 2, "expected native, slang"},
    {"78-contract-native", "[options]\nfrontend native\nclock-gate-contract c.txt\n", 3,
     "clock-gate-contract requires frontend slang"},
    {"79-contract-reset", "[options]\nfrontend slang\nclock-gate-contract c.txt\n[design]\nreset reset high\n",
     5, "clock-gate-contract conflicts with reset"},
    {"80-contract-syntax", "[options]\nfrontend slang\nclock-gate-contract c.txt invalid\n",
     3, "expected clock-gate-contract FILE [start-reset]"},
    {"81-contract-smart", "[options]\nfrontend slang\nclock-gate-contract c.txt\nsmart on\n",
     4, "clock-gate-contract requires smart off"},
    {"82-contract-veval", "[options]\nfrontend slang\nclock-gate-contract c.txt\nveval only\n",
     4, "clock-gate-contract requires veval off"},
    {"83-multi-native", "[options]\nfrontend native\nmulti-clock on\n", 3, "multi-clock requires frontend slang"},
    {"84-four-kind", "[options]\nfrontend slang\nfour-state on\nmode kind\n", 4, "four-state requires mode bmc"},
    {"85-multi-depth", "[options]\nfrontend slang\nmode bmc\nmulti-clock on\n", 4, "explicit depth"},
    {"86-four-bit", SLANG_BMC "four-state on\nlevel bit\n", 6, "level bit"},
    {"87-multi-contract", SLANG_BMC "multi-clock on\nclock-gate-contract gates\n", 6, "clock-gate-contract"},
    {"88-four-const", SLANG_BMC "four-state on\nundriven const\n", 6, "undriven const"},
    {"89-multi-reset", SLANG_BMC "multi-clock on\n[design]\nreset rst high\n", 7, "conflicts with reset"},
    {"90-four-value", "[options]\nfour-state only\n", 2, "expected off, on"},
    {"91-multi-value", SLANG_BMC "multi-clock single\n", 5, "expected auto, on, off"},
    {"92-multi-kind", "[options]\nfrontend slang\nmode kind\nmulti-clock on\n", 4, "multi-clock requires mode bmc"},
    {"93-certify-veval", "[options]\ncertify on\nveval on\n", 3, "certify on requires veval off"},
    {"haggis-value", "[options]\nhaggis yes\n", 2, "expected on, off, only"},
    {"haggis-smart", "[options]\nsmart only\nhaggis only\n", 3, "at most one"},
    {"haggis-veval", "[options]\nhaggis only\nveval only\n", 3, "at most one"},
    {"haggis-compose", COMPOSE "haggis on\n", 10, "mode compose requires haggis off"},
    {"haggis-model", MODEL "[options]\nhaggis only\n", 4, "haggis only: does not apply"},
    {"haggis-undriven", "[options]\nfrontend slang\nundriven const fifo.en\nhaggis on\n", 4,
     "per-signal undriven requires haggis off"},
    {"haggis-contract", "[options]\nfrontend slang\nclock-gate-contract c.txt\nhaggis only\n", 4,
     "clock-gate-contract requires haggis off"},
    {"haggis-multi", SLANG_BMC "multi-clock on\nhaggis on\n", 6, "multi-clock requires haggis off"},
    {"haggis-four", SLANG_BMC "four-state on\nhaggis only\n", 6, "four-state requires haggis off"},
    {"94-compose-unknown-past", COMPOSE "[obligation a]\nmode kind\npast z\nproperty fifo.p\n", 12,
     "past: unknown obligation 'z'"},
    {"95-escaped-unescaped-space", "[files]\nrtl/fifo.sv\n[options]\nmode compose\ngoal fifo.a .b\n"
     "[obligation a]\nmode kind\nproperty fifo.p\n", 5, "expected one property name"},
    {"96-escaped-empty-id", COMPOSE "[obligation a]\nmode kind\nproperty fifo.\\ .p\n", 12,
     "expected one property name"},
    {"97-escaped-double-space", COMPOSE "[obligation a]\nmode kind\nproperty fifo.\\a  .p\n", 12,
     "expected one property name"},
    {"98-escaped-mid-backslash", COMPOSE "[obligation a]\nmode kind\nproperty fifo.a\\b .p\n", 12,
     "expected one property name"}
};
#undef SLANG_BMC
#undef MODEL
#undef COMPOSE

} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 4, "expected fixture directory, CLI expectations file and CPU count");
        const fs::path dir = argv[1];
        const std::uint64_t cpus = *argv[3] ? std::stoull(argv[3]) : std::max(1u, std::thread::hardware_concurrency());
        positive_cases(dir, cpus);
        compose_cases(dir);
        std::ofstream expectations(argv[2]);
        for (const auto& test : invalid) {
            const auto file = dir / (std::string(test.filename) + ".salt");
            write(file, test.input);
            error_at(file, {}, test.line, test.mention);
            expectations << file.string() << '\t' << test.line << '\t' << test.mention << '\n';
        }
        expectations.close();
        require(bool(expectations), "could not write CLI expectations");
        std::cout << "Front API tests passed.\n";
    } catch (const std::exception& error) {
        std::cerr << "Front API test failed: " << error.what() << '\n';
        return 1;
    }
}
