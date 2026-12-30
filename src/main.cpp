#include "front/front.hpp"
#include "check/run.hpp"
#include "version.h"

#include <charconv>
#include <iostream>

namespace {
using namespace crisp::front;

constexpr char usage[] =
    "Usage: crisp [--multi-clock] [--four-state] FILE.salt [TASK...]\n"
    "       crisp --export-aiger PATH [--export-rounds N] FILE.salt [TASK]\n"
    "       crisp --routes PATH FILE.salt [TASK]\n"
    "       crisp --help\n"
    "       crisp --version\n\n"
    "  --routes PATH  Write typed route and step hints for compose cuts.\n"
    "  --export-aiger Write a compose goal cone. Cuts in obligation open have no driver.\n"
    "                 It is for a search: a counterexample in it need not be one of the design.\n"
    "  --export-rounds  How far to follow unnamed constraints, for example of memory reads (default 0).\n"
    "  --multi-clock  Force event slots, overriding multi-clock auto or off.\n"
    "  --four-state   Preserve X and Z values for the selected tasks.\n"
    "Both require frontend slang, mode bmc and an explicit depth in [options].\n";

void print_task(const Task& task) {
    std::cout << (task.name ? task.name->value : "(default task)") << '\n';
    std::cout << "  files";
    for (const auto& file : task.files) std::cout << "  " << file.value.string();
    std::cout << '\n';
    if (task.top) std::cout << "  top      " << task.top->value << '\n';
    if (task.clock) std::cout << "  clock    " << task.clock->value << '\n';
    if (task.reset) {
        const auto& reset = task.reset->value;
        std::cout << "  reset    " << reset.signal << (reset.polarity == Polarity::low ? " low\n" : " high\n");
    }
    for (const auto& dir : task.includes) std::cout << "  include  " << dir.value.string() << '\n';
    for (const auto& define : task.defines) {
        std::cout << "  define   " << define.value.name;
        if (define.value.value) std::cout << ' ' << *define.value.value;
        std::cout << '\n';
    }
    for (const auto& param : task.params)
        std::cout << "  param    " << param.value.name << ' ' << param.value.value << '\n';

    std::cout << "  options  mode " << spelling(task.mode.value) << ", level " << spelling(task.level.value)
              << (sat_backend(task) ? " (MiniSAT: BTOR2 constant array)" : "");
    if (!model_task(task)) {
        std::cout << ", smart " << spelling(task.smart.value) << ", veval " << spelling(task.veval.value)
                  << ", undriven " << spelling(task.undriven.value)
                  << ", rtl-mode " << spelling(task.rtl_mode.value)
                  << ", frontend " << spelling(task.frontend.value);
        if (task.frontend.value == Frontend::slang || task.multi_clock.source)
            std::cout << ", multi-clock " << spelling(task.multi_clock.value);
        if (task.four_state.value) std::cout << ", four-state on";
        if (task.haggis.source) std::cout << ", haggis " << spelling(task.haggis.value);
    }
    if (task.certify.value) std::cout << ", certify on";
    if (task.clock_gate_contract) {
        const auto& contract = task.clock_gate_contract->value;
        std::cout << ", clock-gate-contract " << contract.file.string();
        if (contract.start_reset) std::cout << " start-reset";
    }
    if (task.seed.source) std::cout << ", seed " << task.seed.value;
    if (task.depth) std::cout << ", depth " << task.depth->value;
    for (const auto& setting : task.undriven_overrides)
        std::cout << "\n  undriven " << spelling(setting.value.mode) << ' ' << setting.value.signal;
    if (!task.properties.empty()) {
        std::cout << "\n  properties";
        for (const auto& pattern : task.properties) std::cout << "  " << pattern.value;
    }
    std::cout << "\n  resource thread " << task.thread.value << ", ram ";
    if (task.ram_mib) std::cout << task.ram_mib->value << " MiB";
    else std::cout << "unlimited";
    std::cout << ", timeout " << task.timeout_seconds.value << "s\n";
}

std::string one_line(std::string_view text) {
    std::string out;
    for (char c : text) {
        if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else out += c;
    }
    return out;
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--help") {
        std::cout << usage;
        return 0;
    }
    if (argc == 2 && std::string_view(argv[1]) == "--version") {
        std::cout << "crisp " << CRISP_VERSION << " (" << CRISP_COMMIT << ")\n" << CRISP_PINS;
        return 0;
    }
    CliOptions cli;
    const char* file = nullptr;
    const char* output = nullptr;
    std::size_t rounds = 0;
    bool routes = false;
    std::vector<std::string> names;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--export-aiger" || arg == "--routes") {
            routes = arg == "--routes";
            if (output || ++i == argc || !*argv[i]) {
                std::cerr << "crisp: expected one export option and PATH\n";
                return 2;
            }
            output = argv[i];
        } else if (arg == "--export-rounds") {
            const std::string_view count = ++i < argc ? argv[i] : "";
            const auto [end, error] = std::from_chars(count.data(), count.data() + count.size(), rounds);
            if (error != std::errc{} || end != count.data() + count.size()) {
                std::cerr << "crisp: expected --export-rounds N\n";
                return 2;
            }
        } else if (arg == "--multi-clock" || arg == "--four-state") {
            auto& flag = arg == "--multi-clock" ? cli.multi_clock : cli.four_state;
            if (flag) {
                std::cerr << "crisp: duplicate option '" << arg << "'\n";
                return 2;
            }
            flag = true;
        } else if (argv[i][0] == '-') {
            std::cerr << "crisp: unexpected option '" << one_line(arg) << "'; see --help\n";
            return 2;
        } else if (!file) file = argv[i];
        else names.emplace_back(arg);
    }
    if (!file) {
        std::cerr << "crisp: expected FILE.salt [TASK...]; see --help\n";
        return 2;
    }
    const auto result = prepare_tasks(file, names, cli);
    if (const auto* error = std::get_if<FrontError>(&result)) {
        std::cerr << "crisp: ";
        if (error->line) std::cerr << one_line(error->file.string()) << ':' << *error->line << ": ";
        std::cerr << one_line(error->message) << '\n';
        return 2;
    }
    const auto& tasks = std::get<std::vector<Task>>(result);
    if (output) {
        try {
            if (tasks.size() != 1 || tasks.front().mode.value != Mode::compose)
                throw std::runtime_error("export requires one compose task");
            crisp::check::export_hints(tasks.front(), output, routes, rounds);
            return 0;
        } catch (const std::exception& error) {
            std::cerr << "crisp: " << error.what() << '\n';
            return 2;
        }
    }
    crisp::check::Summary summary;
    for (const auto& task : tasks) {
        print_task(task);
        try {
            crisp::check::run(task, summary, tasks.size() > 1);
        } catch (const std::exception& error) {
            std::cerr << "crisp: " << error.what() << '\n';
            summary.error = true;
        }
    }
    std::cout << tasks.size() << (tasks.size() == 1 ? " task, " : " tasks, ")
              << summary.proved << " proved, " << summary.passed << " passed, "
              << summary.refuted << " refuted, " << summary.unknown << " unknown; vacuity: "
              << summary.triggered << " triggered, " << summary.not_triggered << " not triggered, "
              << summary.never_triggered << " never triggered, " << summary.unchecked << " unchecked\n";
    return summary.exit_code();
}
