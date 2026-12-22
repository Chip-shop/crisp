"""Replay the shortest reset pulse from both forms of the same witness."""

from pathlib import Path
import re
import subprocess
import sys

run = subprocess.run(
    [*sys.argv[1:], "--frontend", "slang-strict", "--slang-multi-clock",
     "--bound", "5", "--trace", "--vcd", "-", Path(__file__).with_suffix(".sv")],
    stdout=subprocess.PIPE, text=True)
assert run.returncode == 10, run.stdout
text, vcd = run.stdout.split("$date")
assert "::" not in vcd and "::" not in text
assert re.findall(r"^Slot (.*)$", text, re.M) == [
    "0", "1", "2", "3", "4", "5 (decision)"]
assert re.findall(r"^#(\d+)$", vcd, re.M) == list("012345")

names = dict(re.findall(r"\$var \w+ 1 (\S+) (\w+) ", vcd))
levels = {}
previous = None
for t, changes in enumerate(re.split(r"^#\d+\n", vcd, flags=re.M)[1:]):
    for bit, code in re.findall(r"^([01])(\S+)$", changes, re.M):
        levels[names[code]] = int(bit)
    clk, rst = map(int, ("00", "10", "00", "01", "00", "10")[t])
    assert (levels["clk"], levels["rst"]) == (clk, rst)
    state = dict(clk=clk, rst=rst, r=1, seen=0, fell=0, released=0, taken=0)
    if previous:
        state.update(previous, clk=clk, rst=rst)
        if clk and not previous["clk"]:
            state.update(seen=1, r=1)
        if previous["clk"] and not clk:
            state["fell"] = 1
        if rst:
            state["r"] = 0
        if previous["rst"] and not rst:
            state["released"] = 1
    state.update(gate=clk & state["seen"], copy=state["r"])
    if state["gate"]:
        state["taken"] = 1
    assert levels == state, (t, levels, state)
    slot = text.split(f"Slot {t}")[1].split("Slot ")[0]
    for region, expected in (("S", previous or state), ("O", state)):
        values = re.findall(rf"  {region}\.main\.(\w+) = ([01])", slot)
        assert {k: int(v) for k, v in values} == expected
    if t in (1, 5):
        event = f"posedge main.gate wave {2 if t == 1 else 1}"
        assert event in changes and event in slot
        assert previous["copy"] == (t == 1)
    previous = state
