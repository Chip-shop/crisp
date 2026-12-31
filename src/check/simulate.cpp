#include "simulate.hpp"
#include "process.hpp"
#include "slang-to-ebmc/slang_simulate.h"

#include <algorithm>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <thread>
#include <unistd.h>

namespace crisp::check {
namespace {
namespace fs = std::filesystem;
using std::string;
using std::to_string;

void emit(const front::Task& task, bool check) {
    auto p = plan_simulation(task, "sim_0.sv");
    auto selected = [&](const string& name) {
        return check && (task.properties.empty() || std::any_of(task.properties.begin(), task.properties.end(),
            [&](const auto& pattern) { return front::pattern_matches(pattern.value, name); }));
    };
    std::ofstream inventory("inventory"), sv("crisp_sim_tb.sv");
    for (auto* file : {&inventory, &sv}) file->exceptions(std::ios::badbit | std::ios::failbit);
    if (p.inferred_reset) inventory << "reset " << p.reset << ' ' << p.active_low << '\n';
    for (auto& [name, why] : p.skipped_assumes)
        inventory << "assume " << std::quoted(name) << ' ' << std::quoted(why) << '\n';
    for (auto& [name, why] : p.skipped_asserts)
        if (selected(name)) inventory << "skip " << std::quoted(name) << ' ' << std::quoted(why) << '\n';
    for (auto& [name, why] : p.skipped_covers)
        if (selected(name)) inventory << "skip_cover " << std::quoted(name) << ' ' << std::quoted(why) << '\n';

    const auto clock_id = p.signal(p.clock), reset_id = p.signal(p.reset);
    const auto clk = p.clock.empty() ? "crisp_sim_clk" : "drive_" + clock_id;
    sv << "/*verilator tracing_off*/\nmodule crisp_sva_mon(input logic clk);\n"
          "bit [8:0] past_valid = 0;\n" << p.registers <<
          "always_ff @(posedge clk) begin\nif (past_valid < 256) past_valid <= past_valid + 1;\n" << p.updates <<
          "end\nwire assume_ok = " << p.assume_ok << ";\n";
    string samples, triggers;
    unsigned index = 0, assertions = 0;
    bool covers = false;
    for (auto& c : p.checks) {
        if (!selected(c.name)) continue;
        inventory << (c.cover ? "cover " : "check ") << std::quoted(c.name) << '\n';
        auto id = to_string(index++);
        sv << "wire assert_trig_" << id << " = " << c.trigger << ";\n"
           << "wire assert_fail_" << id << " = " << c.failure << ";\n";
        triggers += "bit seen_" + id + " = 0;\n";
        samples += "if (!seen_" + id + " && dut.crisp_shadow.assert_trig_" + id +
                   ") begin seen_" + id + " = 1; $fdisplay(fd, \"trigger " + id + "\"); end\n";
        if (c.cover) {
            covers = true;
            continue;
        }
        ++assertions;
        triggers += "bit failed_" + id + " = 0;\n";
        samples += "if (!failed_" + id + " && dut.crisp_shadow.assert_fail_" + id + ") begin\n"
                   "  failed_" + id + " = 1; failures++; $fdisplay(fd, \"fail " + id + " %0d\", cycles);\nend\n";
    }
    sv << "endmodule\nbind " << p.top << " crisp_sva_mon crisp_shadow(.clk("
       << (p.clock.empty() ? "$root.crisp_sim_tb.crisp_sim_clk" : "\\" + p.clock + " ") << "));\n"
          "/*verilator tracing_on*/\nmodule crisp_sim_tb;\n";
    if (p.clock.empty()) sv << "bit crisp_sim_clk;\n";
    sv << triggers;
    string backup, restore;
    auto driver = [&](const string& port, const string& path) {
        sv << "type(dut." << path << ") drive_" << port << ", prev_" << port << ";\n";
        backup += "prev_" + port + " = drive_" + port + ";\n";
        restore += "drive_" + port + " = prev_" + port + ";\n";
    };
    for (auto& [name, port] : p.ports) driver(port, "\\" + name + " ");
    for (auto& [id, path] : p.choices) {
        driver(id, path);
        sv << "assign dut." << path << " = drive_" << id << ";\n";
    }
    sv << p.top;
    for (size_t i = 0; i < task.params.size(); ++i) {
        auto& param = task.params[i].value;
        sv << (i ? ", " : " #(") << "." << param.name << "(" << param.value << ")";
    }
    if (!task.params.empty()) sv << ")";
    sv << " dut(";
    for (auto& [name, port] : p.ports)
        sv << (name == p.ports.begin()->first ? "" : ", ") << ".\\" << name << " (drive_" << port << ")";
    sv << R"SV();
function automatic longint unsigned pick(input longint unsigned lo, hi, input bit uniform_draw = 0);
  case (uniform_draw ? 7 : $urandom_range(7))
    0: return lo;
    1: return hi;
    2: return lo + 64'(hi > lo);
    default: return lo + 64'({1'b0,$urandom,$urandom} % (hi - lo + 65'd1));
  endcase
endfunction
int run_id, fd, cycles = 0, reset_left = 0;
int failures = 0;
bit accepted, prime_holds = 0;
initial begin
  void'($value$plusargs("run=%d", run_id));
  fd = $fopen("events", "w");
  $dumpfile("trace.vcd");
  $dumpvars(0, dut);
)SV";
    string random, constants;
    for (auto& leaf : p.inputs) {
        if (leaf.path == clock_id || leaf.path == reset_id) continue;
        auto target = "drive_" + leaf.path;
        sv << SimPlan::drive(target, "'0");
        auto words = to_string((leaf.width + 31) / 32);
        auto& draws = leaf.path.rfind("const_", 0) == 0 ? constants : random;
        draws += "case ($urandom_range(7))\n0: " + SimPlan::drive(target, "'0") +
                  "1: " + SimPlan::drive(target, "'1") + "2: " + SimPlan::drive(target, "$urandom_range(7)") +
                  "default: " + SimPlan::drive(target, "{" + words + "{$urandom}}") + "endcase\n";
    }
    auto tick = "#1 " + clk + " = 1; #1 " + clk + " = 0;\n";
    sv << clk << " = 0;\n" << constants;
    if (!p.reset.empty()) sv << "drive_" << reset_id << " = 0;\n";
    // Snapshot settled time-zero values before reset or the first input draw.
    if (!p.initials.empty()) sv << "#0;\n" << p.initials;
    if (!p.reset.empty())
        sv << "drive_" << reset_id << " = " << p.active_low << "; #1;\n"
           << "drive_" << reset_id << " = " << !p.active_low << "; #1;\n"
              "reset_left = 1 + run_id % 4;\n";
    // Verilator can resume the first #0 in the same scheduler pass as the
    // falling edge. Start drawing in a separate delta so even attempt one settles.
    sv << "repeat (reset_left + " << (check ? task.depth->value : 256) << ") begin\n  #0;\n"
       << backup << "  accepted = 0;\n  for (int attempt = 0; attempt < 256; attempt++) begin\n" << random
       << (constants.empty() ? "" : "if (dut.crisp_shadow.past_valid == 0 && attempt != 0) begin\n" + constants + "end\n")
       << "#0;\n"
       << "prime_holds = (reset_left == 1" << (constants.empty() ? "" : " || dut.crisp_shadow.past_valid == 0")
       << ") && attempt == 0;\n"
       << "    repeat (4) begin\n"
       << p.constraints << (p.constraints.empty() ? "" : "#0;\n")
       << p.holds << (p.holds.empty() ? "" : "#0;\n")
       << R"SV(      if (dut.crisp_shadow.assume_ok === 1'b1) begin accepted = 1; break; end
    end
    if (accepted) break;
  end
  if (!accepted) begin
 )SV" << restore << R"SV(    #0;
    $display("CRISP_SIM_EXHAUSTED run=%0d cycle=%0d", run_id, cycles);
    $fdisplay(fd, "%s %0d", reset_left > 0 ? "reset_exhausted" : "exhausted", cycles);
    break;
  end
)SV";
    if (!p.reset.empty())
        sv << "  if (reset_left > 0) begin\n" << tick <<
              "    reset_left--;\n    if (reset_left == 0) drive_" << reset_id << " = " << p.active_low <<
              ";\n    continue;\n  end\n";
    sv << samples << tick << "  cycles++;\n";
    if (assertions && !covers) sv << "  if (failures == " << assertions << ") break;\n";
    sv << R"SV(end
$fdisplay(fd, "cycles %0d", cycles);
$fclose(fd);
$finish;
end
endmodule
)SV";
}

void redirect(const fs::path& dir) {
    fs::current_path(dir);
    if (::setenv("TMPDIR", dir.c_str(), 1) || !std::freopen("simulation.log", "w", stdout) ||
        ::dup2(STDOUT_FILENO, STDERR_FILENO) < 0) throw os_error("redirect simulation");
}

} // namespace

Simulation run_sva_simulation(const front::Task& task, const fs::path& dir, Deadline deadline, bool check) {
    Simulation sim;
    auto verilator = find_on_path("verilator");
    if (verilator.empty()) throw std::runtime_error("mode simulate requires verilator on PATH");
    fs::create_directories(dir);
    const auto threads = task.thread.value ? task.thread.value : std::thread::hardware_concurrency();
    const auto jobs = std::clamp<std::uint64_t>(threads, 1, 4);
    // Allow 256 attempts with four passes of constraint and hold settles per edge.
    std::vector<string> args{fs::absolute(verilator), "--binary", "--timing", "--no-assert", "-Wno-fatal",
                             "--trace", "--x-initial", "unique", "--x-assign", "unique",
                             "--converge-limit", "4096", "--top-module", "crisp_sim_tb", "-j", to_string(jobs)};
    for (auto& d : task.defines) args.push_back("-D" + d.value.name + (d.value.value ? "=" + *d.value.value : ""));
    for (auto& i : task.includes) args.push_back("-I" + i.value.string());
    args.insert(args.end(), {"sim_0.sv", "crisp_sim_tb.sv"});
    auto built = run_tool(task, args, deadline, [&] {
        redirect(dir);
        emit(task, check);
    });
    std::ifstream inventory(dir / "inventory");
    string kind, name, reason;
    std::vector<Simulation::Result> skipped;
    while (inventory >> kind >> std::quoted(name)) {
        if (kind == "reset") {
            bool low;
            inventory >> low;
            sim.inferred_reset = front::Reset{name, low ? front::Polarity::low : front::Polarity::high};
            if (check) std::cout << "  inferred_reset " << name << (low ? " low\n" : " high\n");
        } else if (kind == "skip" || kind == "skip_cover" || kind == "assume") {
            inventory >> std::quoted(reason);
            if (kind == "assume") {
                std::cerr << "crisp: skipped assume " << name << ": " << reason << '\n';
                sim.skipped_assumes.emplace_back(name, reason);
            } else skipped.push_back({name, reason, kind == "skip_cover", false, {}});
        } else sim.properties.push_back({name, {}, kind == "cover", false, {}});
    }
    sim.properties.insert(sim.properties.end(), skipped.begin(), skipped.end());
    if (built.timed_out || built.status) {
        if (check) {
            std::cerr << (built.timed_out ? "simulation timeout\n" : "simulation build failed\n");
            if (!built.timed_out) std::cerr << std::ifstream(dir / "simulation.log").rdbuf();
        }
        return sim;
    }
    for (unsigned run = 0; run < 8; ++run) {
        if (std::chrono::steady_clock::now() >= deadline) return sim;
        fs::remove(dir / "events");
        auto result = run_tool(task, {(dir / "obj_dir/Vcrisp_sim_tb").string(), "+run=" + to_string(run),
                               "+verilator+rand+reset+2", "+verilator+seed+" + to_string(task.seed.value + run)},
                               deadline, [&] { redirect(dir); });
        if (result.timed_out || result.status) {
            if (check) std::cerr << "crisp: simulation stopped at run " << run << (result.timed_out ? " (timeout)" : " (error)") << '\n';
            return sim;
        }
        std::ifstream events(dir / "events");
        auto wave = dir / ("run" + to_string(run) + ".vcd");
        std::uint64_t value;
        bool done = false;
        while (events >> kind >> value) {
            if (kind == "cycles") {
                done = true;
                sim.cycles += value;
                if (value && fs::is_regular_file(dir / "trace.vcd") && fs::file_size(dir / "trace.vcd")) {
                    fs::rename(dir / "trace.vcd", wave);
                    sim.traces.push_back(wave);
                }
            } else if (kind == "exhausted" || kind == "reset_exhausted") {
                sim.exhausted = true;
                if (check) std::cout << "CRISP_SIM_EXHAUSTED run=" << run << " cycle=" << value
                                     << (kind == "reset_exhausted" ? " during reset" : "") << '\n';
            } else if (kind == "trigger") sim.properties.at(value).triggered = true;
            else if (kind == "fail") {
                auto& property = sim.properties.at(value);
                if (property.witness.empty()) property.witness = wave;
                events >> value;
                std::cout << "CRISP_SIM_FAIL prop=" << property.name << " run=" << run << " cycle=" << value << '\n';
            }
        }
        if (!done) return sim;
    }
    // A relaxed environment is useful for exploration but cannot supply positive examples.
    sim.complete = sim.skipped_assumes.empty();
    return sim;
}
} // namespace crisp::check
