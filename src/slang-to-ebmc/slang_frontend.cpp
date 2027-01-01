#include "slang_frontend.h"

#include <util/cmdline.h>

#include <ebmc/ebmc_error.h>

#include "slang_options.h"

std::string slang_clock_mode(const cmdlinet &cmd)
{
  const auto mode = cmd.value_opt("slang-clock-mode").value_or("auto");
  if(
    cmd.isset("slang-clock-mode") &&
    (cmd.get_values("slang-clock-mode").size() != 1 ||
     (mode != "auto" && mode != "single" && mode != "multi")))
    throw ebmc_errort{}.with_exit_code(2)
      << "--slang-clock-mode expects auto, single or multi";
  if(!cmd.isset("slang-multi-clock"))
    return mode;
  if(mode == "single")
    throw ebmc_errort{}.with_exit_code(2)
      << "--slang-multi-clock conflicts with --slang-clock-mode single";
  return "multi";
}

bool slang_requires_lowering(const cmdlinet &cmd)
{
  return cmd.isset("four-state") || slang_clock_mode(cmd) == "multi" ||
         cmd.isset("clock-aliases") || cmd.isset("clock-gate-contract") ||
         cmd.isset("clock-gate-start-reset") ||
         cmd.isset("slang-check-qualifiers") ||
         cmd.isset("assert-diagnostic-tasks") ||
         cmd.isset("ignore-diagnostic-tasks");
}

static thread_local std::string announced_reset;

void slang_initial_reset(std::string expression)
{
  announced_reset = std::move(expression);
}

std::string slang_reset(const cmdlinet &cmd)
{
  return cmd.isset("reset") ? cmd.get_value("reset") : announced_reset;
}

static bool slang_selected(const cmdlinet &cmd)
{
  const auto selector = cmd.get_value("frontend");
  return selector == "slang" || selector == "slang-strict";
}

std::string slang_frontendt::options() const
{
  return "(slang-default-clock):(clock-aliases)(slang-check-qualifiers)"
         "(slang-clock-mode):(slang-multi-clock)"
         "(clock-gate-contract):(clock-gate-start-reset)"
         "(assert-diagnostic-tasks):(ignore-diagnostic-tasks)(four-state)";
}

std::string slang_frontendt::help() const
{
  return
    // clang-format off
    " {y--slang-clock-mode} {uauto|single|multi}\t auto (default) uses cycles for a single clock and event slots for multiple clocks or mixed edges. Force cycles with single or slots with multi.\n"
    " {y--slang-multi-clock}\t alias for --slang-clock-mode multi. Event slots with Slang, one top, word-level --bound N, SAT/SMT, immediate and deferred checks, deterministic clocked sequences and aborts, traces and inspection only\n"
    " \t excludes other engines, exports, resident injection, -p, --reset, --cutpoint, --ignore-initial, --initial-zero, --undriven, --slang-default-clock, --clock-aliases and gate contracts\n"
    " {y--four-state}\t preserve X/Z in integral storage, operators, selects and sampled history with Slang and one top\n"
    " \t requires word-level --bound N for SAT/SMT checks. Supports traces and inspection. Same exclusions as --slang-multi-clock. Automatic clock selection also applies with --four-state.\n"
    " {y--clock-aliases}\t prove scalar clock aliases in the slang frontend\n"
    " {y--clock-gate-contract} {ufile}\t check and model a clock gate contract (implies --clock-aliases)\n"
    " {y--clock-gate-start-reset}\t require initial reset under the gate contract\n"
    " {y--assert-diagnostic-tasks} {ulist}\t assert selected procedural tasks (warning,error)\n"
    " {y--ignore-diagnostic-tasks}\t discard $info and unselected $warning messages, retaining argument effects\n"
    " {y--slang-check-qualifiers}\t slang: assert unique, unique0 and priority checks on if and case statements\n"
    " {y--slang-default-clock} {uname}\t slang: clock unclocked properties of a single-module design by posedge of its 1-bit input name\n";
  // clang-format on
}

void slang_frontendt::resolve_options(cmdlinet &cmd) const
{
  if(!cmd.isset("slang-clock-mode"))
    return;
  if(slang_clock_mode(cmd) == "multi")
    cmd.set("slang-multi-clock");
  if(!slang_selected(cmd))
    throw ebmc_errort{}.with_exit_code(2)
      << "--slang-clock-mode requires --frontend slang or slang-strict";
}

void slang_frontendt::check_options(const cmdlinet &cmd) const
{
  // The option is a slang lowering choice; the native frontend has no use for
  // it. A slang run that falls back to native ignores it.
  if(cmd.isset("slang-default-clock") && !slang_selected(cmd))
    throw ebmc_errort{}.with_exit_code(2)
      << "--slang-default-clock requires --frontend slang or slang-strict";
  if(!slang_requires_lowering(cmd))
    return;
  const auto *options = cmd.isset("slang-check-qualifiers")
                          ? "--slang-check-qualifiers requires"
                          : "clock and diagnostic options require";
  if(!slang_selected(cmd))
    throw ebmc_errort{}.with_exit_code(2)
      << options << " --frontend slang or slang-strict";
  for(const auto &file : cmd.args)
    if(const auto dot = file.rfind('.'); dot != std::string::npos)
      if(const auto ext = file.substr(dot + 1); ext != "v" && ext != "sv")
        throw ebmc_errort{}.with_exit_code(2) << options << " Verilog sources";
}

void slang_register_frontend()
{
  static slang_frontendt frontend;
  register_typed_frontend(frontend);
}
