"""Compare cycle safety verdicts with an event-slot reference."""

from pathlib import Path
import re
import subprocess
import sys


def check(source, mode, args, expected):
    run = subprocess.run(
        [sys.argv[1], "--frontend", "slang-strict", "--slang-clock-mode", mode,
         *args.split(), Path(__file__).parent / source],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30)
    verdicts = dict(re.findall(
        r"^\[main\.(\S+)\] .*: (\w+)(?: up to bound \d+)?$", run.stdout, re.M))
    assert run.returncode == 10 and verdicts == expected, (run.args, run.stdout)


registers = dict.fromkeys("inherited sync_ok async_ok combined mixed_ok canceled".split(),
                          "PROVED")
registers.update(dict.fromkeys(
    "first sync_bad async_bad combined_bad mixed_bad delayed_bad".split(), "REFUTED"))
for engine in ["--bound 4", "--k-induction --bound 5 --buechi", "--ic3 --buechi"]:
    check("m2-sampling/register-disable.sv", "single", engine, registers)
check("m2-sampling/register-disable.sv", "multi", "--bound 9", registers)
