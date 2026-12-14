#!/usr/bin/env python3
"""Generate private Crisp inputs from a Large Lemma Miners checkout."""

import argparse
import csv
import re
from pathlib import Path


CONFIGS = {
    "e1_kind": ("kind", "word", 1),
    "e1_bmc": ("bmc", "word", 30),
    "e2_kind": ("kind", "word", 1),  # The runner doubles k within one campaign budget.
    "e2_pdr": ("pdr", "auto", None),
    "e3": ("kind", "word", 20),
    "e3b": ("kind", "word", 20),
}
SUBSETS = ("main_experiment", "hard")
NON_CODE = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"', re.S)
MODULE = re.compile(r"\bmodule\s+([a-zA-Z_][\w$]*)\b")
END = re.compile(r"\bendmodule\b")
PROP = re.compile(r"\bproperty\s+prop\s*;(.*?)\bendproperty\b", re.S)
CLOCK = re.compile(r"@\s*\(\s*(posedge|negedge)\s+([\w$]+)\s*\)")
RESET = re.compile(r"\binput(?:\s+(?:reg|logic|wire))?\s+rst\b")
IDENT = r"[a-zA-Z_][\w$]*"
INJECTED = "    assert property(prop);\n"


def code_only(text):
    return NON_CODE.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), text)


def group(text, start):
    depth = 0
    for i in range(start, len(text)):
        if text[i] == "(":
            depth += 1
        elif text[i] == ")":
            depth -= 1
            if not depth:
                return text[start + 1:i], i + 1
    raise ValueError("unbalanced module parameter or port list")


def new_port_list(text):
    text = text.lstrip()
    if text.startswith("#"):
        _, stop = group(text, text.index("("))
        text = text[stop:].lstrip()
    return group(text, 0) if text.startswith("(") else ("", 0)


def input_clock(body, clock):
    header, _ = new_port_list(body)
    direction = ""
    for field in header.split(","):
        match = re.match(r"\s*(input|output|inout)\b", field)
        if match:
            direction = match[1]
        if re.search(r"\b" + clock + r"\s*$", field):
            return direction == "input" or (
                not direction and bool(re.search(r"\binput\b[^;()]*\b" + clock + r"\b[^;()]*;", body)))
    return False


def mapped_clocks(bodies, top, owner, clock):
    children = {}
    for name, body in bodies.items():
        children[name] = []
        for match in re.finditer(r"\b(" + "|".join(map(re.escape, bodies)) + r")\b\s*(?=[#\w])", body):
            rest = body[match.end():]
            if rest.startswith("#"):
                if not re.match(r"#\s*\(", rest):
                    continue
                _, stop = group(rest, rest.index("("))
                rest = rest[stop:].lstrip()
            instance = re.match(IDENT + r"\s*\(", rest)
            if instance:
                ports, stop = group(rest, instance.end() - 1)
                if re.match(r"\s*[,;]", rest[stop:]):
                    children[name].append((match[1], ports))

    def walk(parent, seen):
        if parent == owner:
            return [clock]
        if parent in seen:
            return []
        mapped = []
        for child, ports in children[parent]:
            for signal in walk(child, seen | {parent}):
                if signal is None:
                    mapped.append(None)
                    continue
                named = re.search(r"\.\s*" + re.escape(signal) + r"\s*\(\s*(" + IDENT + r")\s*\)", ports)
                if named:
                    mapped.append(named[1])
                else:
                    header, _ = new_port_list(bodies[child])
                    formals = [p.split()[-1] for p in header.split(",") if p.strip()]
                    actuals = [p.strip() for p in ports.split(",")]
                    i = formals.index(signal) if signal in formals else len(actuals)
                    mapped.append(actuals[i] if i < len(actuals) and re.fullmatch(IDENT, actuals[i]) else None)
        return mapped

    return set(walk(top, set()))


def inspect(text):
    code = code_only(text)
    mods = list(MODULE.finditer(code))
    ends = list(END.finditer(code))
    props = list(PROP.finditer(code))
    if len(props) != 1:
        raise ValueError(f"expected one named property prop; found {len(props)}")
    if not mods or len(mods) != len(ends) or any(
        not mod.end() < end.start() or (i and ends[i - 1].end() > mod.start())
        for i, (mod, end) in enumerate(zip(mods, ends))
    ):
        raise ValueError("missing or ambiguous module boundaries")
    prop = props[0]
    owners = [i for i, (mod, end) in enumerate(zip(mods, ends))
              if mod.end() < prop.start() < prop.end() < end.start()]
    last_prop = list(re.finditer(r"\bendproperty\b", code))[-1]
    if not owners or not prop.start() < last_prop.start() < ends[owners[0]].start():
        raise ValueError("last endproperty does not share the named property's module")
    owner = owners[0]
    bodies = {mod[1]: code[mod.end():end.start()] for mod, end in zip(mods, ends)}
    if len(bodies) != len(mods):
        raise ValueError("duplicate module names")
    body = bodies[mods[owner][1]]
    clocks = CLOCK.findall(prop[1])
    if prop[1].count("@") > len(clocks):
        raise ValueError("property has an unsupported sampling event")
    if not clocks:
        clocks = [
            (m[1], m[2])
            for m in re.finditer(r"\bdefault\s+clocking\s*" + CLOCK.pattern,
                                 body)
        ]
        if not clocks:
            # A Boolean property may have no event control. Do not rewrite it;
            # identify the single clock used by the enclosing RTL for SMART.
            clocks = CLOCK.findall(body)
        if not clocks:
            clocks = [("posedge", name) for name in ("clk", "clock", "Clk")
                      if input_clock(body, name)]
    if len(set(clocks)) != 1 or clocks[0][0] != "posedge":
        found = ", ".join(" ".join(c) for c in sorted(set(clocks))) or "none"
        raise ValueError(f"expected one positive-edge sampling clock; found {found}")
    top = mods[0][1]
    clock_choices = mapped_clocks(bodies, top, mods[owner][1], clocks[0][1])
    if len(clock_choices) != 1 or None in clock_choices:
        raise ValueError(f"cannot map the property clock from {mods[owner][1]} through paper top {top}")
    clock = next(iter(clock_choices))
    if not input_clock(bodies[top], clock):
        raise ValueError(f"{clock} is not an identifiable input of paper top {top}")
    place = text.find("\n", last_prop.end()) + 1
    if not place or place > ends[owner].start():
        raise ValueError("no separate line immediately after last endproperty")
    adjustments = []
    if owner != len(mods) - 1:
        adjustments.append("scope-adjusted")
    if clock != "clk":
        adjustments.append("clock-renamed")
    return top, clock, place, ends[0].start() + (len(INJECTED) if owner == 0 else 0), ",".join(adjustments)


def salt(top, clock, reset, timeout):
    options = ["smart off", "veval off", "rtl-mode relaxed"]
    for name, (mode, level, depth) in CONFIGS.items():
        options.extend((f"{name}: mode {mode}", f"{name}: level {level}"))
        if depth is not None:
            options.append(f"{name}: depth {depth}")
    return "\n".join((
        "[tasks]", *CONFIGS, "", "[files]", "design.sv", "",
        "[design]", f"top {top}", f"clock {clock}", *(("reset rst high",) if reset else ()), "",
        "[options]", *options, "e3: smart on", "",
        "[resource]", "ram 28G", f"timeout {timeout}", "e3: thread 4", "",
    ))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("out", type=Path, help="new directory outside the checkout")
    parser.add_argument("--timeout", type=int, choices=(600, 3600), default=600)
    args = parser.parse_args()
    source = args.checkout.resolve()
    out = args.out.resolve()
    if out == source or source in out.parents:
        parser.error("output must be outside the read-only checkout")
    inputs = [(s, list(sorted((source / "benchmarks" / s).glob("*.sv")))) for s in SUBSETS]
    if not all(paths for _, paths in inputs):
        parser.error("expected .sv files in both benchmark subsets")
    out.mkdir(parents=True)
    with (out / "manifest.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("task", "source", "top", "clock", "status", "reason",
                         "adjustment", "paper_reset", "smart_insert_at"))
        for subset, paths in inputs:
            for src in paths:
                task = f"{subset}/{src.stem}"
                try:
                    with src.open(newline="") as stream:
                        text = stream.read()
                    top, clock, where, smart_insert_at, adjustment = inspect(text)
                except (ValueError, UnicodeError) as error:
                    writer.writerow((task, src, "", "", "misfit", str(error), "", "", ""))
                    continue
                reset = bool(RESET.search(text))
                dest = out / task
                dest.mkdir(parents=True)
                with (dest / "design.sv").open("w", newline="") as stream:
                    stream.write(text[:where] + INJECTED + text[where:])
                (dest / "task.salt").write_text(salt(top, clock, reset, args.timeout))
                writer.writerow((task, src, top, clock, "ready", "", adjustment,
                                 "rst" if reset else "none", smart_insert_at))


if __name__ == "__main__":
    main()
