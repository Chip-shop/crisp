"""Compare cycle safety verdicts with an event-slot reference."""

from pathlib import Path
import re
import subprocess
import sys


def check(source, mode, args, expected):
    frontend = (["--frontend", "ebmc", "--systemverilog"] if mode == "native" else
                ["--frontend", "slang-strict", "--slang-clock-mode", mode])
    run = subprocess.run(
        [sys.argv[1], *frontend,
         *args.split(), Path(__file__).parent / source],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30)
    assert "slang [widening]" not in run.stdout, (run.args, run.stdout)
    verdicts = dict(re.findall(
        r"^\[main\.(\S+)\] .*: (\w+)(?: up to bound \d+)?$", run.stdout, re.M))
    assert run.returncode == 10 and verdicts == expected, (run.args, run.stdout)


slices = dict(same="PROVED", negative="PROVED", wrong="REFUTED")
for engine in ["--bound 4", "--ic3", "--four-state --bound 4"]:
    check("m2-reset/slices.sv", "single", engine, slices)
for engine in ["--bound 5", "--four-state --bound 5"]:
    check("m2-reset/slices.sv", "multi", engine, slices)

registers = dict.fromkeys("inherited sync_ok async_ok combined mixed_ok canceled".split(),
                          "PROVED")
registers.update(dict.fromkeys(
    "first sync_bad async_bad combined_bad mixed_bad delayed_bad".split(), "REFUTED"))
for engine in ["--bound 4", "--k-induction --bound 5 --buechi", "--ic3 --buechi"]:
    check("m2-sampling/register-disable.sv", "single", engine, registers)
check("m2-sampling/register-disable.sv", "multi", "--bound 9", registers)

for source, args, expected in [
    ("m2-hierarchy/hier-disable.sv",
     "--property main.up_state --property main.up_first --property main.up_cancel",
     dict(up_state="REFUTED", up_first="REFUTED", up_cancel="PROVED")),
    ("m2-sampling/child-disable.sv", "-D STATE",
     {"u.check_err": "PROVED", "u.enabled": "REFUTED", "u.mutant": "REFUTED"}),
    ("m2-hierarchy/disable-ports.sv", "",
     dict(direct="PROVED", nested="PROVED", slice="PROVED", wrong="REFUTED")),
]:
    for mode in ["single", "native"]:
        for engine in ["--bound 4", "--ic3 --buechi"]:
            check(source, mode, f"{engine} {args}", expected)
    check(source, "multi", f"--bound 9 {args}", expected)

edges = dict.fromkeys("""
    launch abort_first cold same_edge pause overlap two past_ok depth rise fall stable_ok abort_wait history
    hit pending monitor.proc_ok monitor.proc_hit tick_sample explicit_ok window repeat_ok comb_ok
    next_ok first_ok together both follow_ok rep_range never weak_ok
""".split(), "PROVED")
edges.update(dict.fromkeys("""
    bad_launch monitor.proc_miss no_edges bug late_bug past_bug stable_bug no_hit closed monitor.proc_bad miss repeat_bad
    all_bad inside_bad every_bad either_bad follow_bad
""".split(), "REFUTED"))
edges["monitor.proc_assume"] = "ASSUMED"
source = "soc-sva/gated-edges.sv"
for engine in ["--bound 10", "--ic3 --buechi", "--k-induction --bound 12 --buechi"]:
    check(source, "single", engine, dict(edges, pulse="ASSUMED"))

# Strong liveness needs a loop. The slot reference checks the terminal state
# after the last gated edge, including the absence of a subsequent tick.
edges.update(strong_ok="PROVED", strong_bad="REFUTED", eventually_ok="PROVED",
             eventually_bad="REFUTED", until_bad="REFUTED")
check(source, "single", "--bound 14 -D STRONG", dict(edges, pulse="ASSUMED"))
check(source, "multi", "--bound 21 -D SLOTS",
      {**edges, "assume.1": "ASSUMED", "assume.2": "ASSUMED"})
