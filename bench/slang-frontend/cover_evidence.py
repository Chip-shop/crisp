#!/usr/bin/env python3
"""Validate Boolean cover witnesses against an audited strong dual."""
import argparse
import copy
import json
from pathlib import Path
import re

from differential import (Aag, NATIVE, SLANG, check, command_runner, compare_aiger,
                          diff, digest, model_output, read_symbols, result_lines,
                          typed_differences, without_locations)


ROOT = "Verilog::$root."
NAME = r"[a-zA-Z_]\w*"
TERM = rf"!?{NAME}(?:\s*(?:==|!=)\s*\d+'[bdh][0-9a-fA-F]+)?"
BOOLEAN = re.compile(rf"{TERM}(?:\s*(?:&&|\|\|)\s*{TERM})*")
ITEM = re.compile(rf"(\s*({NAME}):\s*)(assert|assume|cover)( property \(@\(posedge {NAME}\) )(.+)(\);\s*)")


def twin(source, top):
    """Accept only flat, named, single-line properties. Preserve all other bytes."""
    check(not re.search(r"`|\b(?:sequence|endsequence|endproperty|bind|import|let)\b", source),
          "unsupported sequence, binding or preprocessing")
    kinds, lines = {}, []
    for line in source.splitlines(keepends=True):
        item = ITEM.fullmatch(line)
        if item:
            prefix, label, kind, clock, body, tail = item.groups()
            identifier = ROOT + top + "." + label
            check(identifier not in kinds, "duplicate property label")
            kinds[identifier] = kind
            if kind == "cover":
                check(BOOLEAN.fullmatch(body), f"unsupported cover body {body}")
                line = f"{prefix}assert{clock}not strong({body}){tail}"
        lines.append(line)
    check({"cover", "assert"} <= set(kinds.values()), "need both a cover and an assertion")
    return "".join(lines), kinds


def check_twin(source, candidate, top):
    expected, _ = twin(source, top)
    check(candidate == expected, "expected exactly the strong dual")


def check_labels(text, assertions, assumptions):
    symbols = text.partition("\nc\n")[0].splitlines()
    for prefix, names in (("b", assertions), ("c", assumptions)):
        labels = [line for line in symbols if line.startswith(prefix)]
        check(labels == [f"{prefix}{i} {n}" for i, n in enumerate(names)],
              f"AIGER {prefix} labels differ")


def inspect_model(run, elf, mode, src, top, kinds, dual, out, bound):
    tag = mode + (".dual" if dual else ".original")

    def invoke(label, *args, ok=(0,)):
        result = run([elf, "--frontend", mode, "--top", top, src, *args], tag + "." + label, ok=ok)
        check(mode != SLANG or "using --frontend ebmc" not in result.stdout + result.stderr,
              "strict frontend fallback")
        return result

    symbols = read_symbols(without_locations(invoke("symbols", "--show-symbol-table").stdout))
    hierarchy, rtl, text = [invoke(option, "--" + option).stdout for option in
                            ("show-module-hierarchy", "show-rtl", "show-properties")]
    expected = {n: "assert" if dual and k == "cover" else k for n, k in kinds.items()}
    typed = re.findall(r"(?m)^      \d+: verilog_(assert|assume|cover)_property\n"
                       r"          \* identifier: (\S+)$", symbols["Verilog::" + top][1])
    check(len(typed) == len(expected) and {n: k for k, n in typed} == expected,
          f"{tag} unexpected typed property set")
    check({n for n, (_, _, f) in symbols.items() if " property " in f} == kinds.keys(),
          f"{tag} unexpected property symbols")
    assertions = [n for n, k in expected.items() if k == "assert"]
    assumptions = [n for n, k in expected.items() if k == "assume"]
    selection = [] if dual else [a for n in assertions for a in ("--property", n.removeprefix(ROOT))]
    for flag in ("aiger", "btor2"):
        if not dual:
            rejected = invoke(flag + "-all", "--" + flag, "--outfile", out / (tag + ".all." + flag),
                              ok=(6,))
            check(any(f"{flag.upper()}: unsupported property '{n.removeprefix(ROOT)}'" in rejected.stderr
                      for n, k in kinds.items() if k == "cover"), f"{tag} unexpected rejection")
        path = out / (tag + "." + flag)
        invoke(flag, *selection, "--" + flag, "--outfile", path)
    aag = out / (tag + ".aiger")
    model = Aag(aag, invoke("map", *selection, "--show-varmap").stdout, [], top)
    check_labels(aag.read_text(), assertions, assumptions)
    check(list(model.properties) == assertions and len(model.constraints) == len(assumptions),
          f"{tag} AIGER property selection differs")
    btor = (out / (tag + ".btor2")).read_text()
    check(re.findall(r"(?m)^\d+ bad \d+ (\S+)$", btor) == [n.removeprefix(ROOT) for n in assertions]
          and len(re.findall(r"(?m)^\d+ constraint ", btor)) == len(assumptions),
          f"{tag} BTOR2 property selection differs")

    report = out / (tag + ".json")
    result = invoke("bmc", "--bound", str(bound), "--json-result", report,
                    "--vcd", out / tag, ok=(0, 10))
    entries = json.loads(report.read_text())["properties"]
    props = {p["identifier"]: p for p in entries}
    check(len(props) == len(entries) and props.keys() == kinds.keys(), f"{tag} missing or duplicate result")
    check(all(props[n]["status"] == "ASSUMED" for n in assumptions), "dropped assumption")
    lines = result_lines(result.stdout)
    check(len(lines) == len(props) and all(
        any(line.startswith("[" + n.removeprefix(ROOT) + "] ") and
            line.endswith(": " + p["status"]) for line in lines) for n, p in props.items()),
        "printed verdicts and report disagree")
    return (symbols, hierarchy, model_output(rtl), model_output(text),
            lines, result.returncode), model, props


def certificate(stdout, name, trace, wave, endpoint):
    entries = re.findall(rf"(?m)^{re.escape(name)}: ((?:finite bad frame |witness loop ).+)$", stdout)
    if "loop_start" in trace:
        markers = re.findall(r"(?m)^\$comment witness loop (\d+) -> (\d+) \(equal endpoints\) \$end$",
                             wave.read_text())
        check(len(markers) == 1 and int(markers[0][0]) == trace["loop_start"],
              "inconsistent witness loop")
        start, end = markers[0]
        expected = f"witness loop {start} -> {end} (equal endpoints), bad frame {endpoint}"
    else:
        expected = f"finite bad frame {endpoint} has an infinite extension by totality"
    check(entries == [expected], "witness certificate differs from trace")


def validate(out, mode, bound, kinds, selected, dual, original, other):
    """Replay both traces, including the original cover inputs at its own endpoint."""
    def replay(identifier, prop, suffix, model, hit=False):
        trace = prop.get("trace", {})
        endpoint = len(trace.get("states", [])) - 1
        check(0 <= endpoint <= bound, "missing or out-of-bound witness")
        prefix = mode + suffix
        name = identifier.removeprefix(ROOT)
        wave = out / (prefix + "." + name + ("_witness.vcd" if hit else "_counterexample.vcd"))
        stdout = (out / (prefix + ".bmc.stdout")).read_text()
        certificate(stdout, name, trace, wave, endpoint)
        model.replay(identifier, trace, wave, concrete=True)
        return endpoint

    outcomes = {}
    proof, miss = f"PROVED up to bound {bound}", f"REFUTED up to bound {bound}"
    for identifier, kind in kinds.items():
        a, b = original[identifier], other[identifier]
        statuses = a["status"], b["status"]
        if kind == "assume":
            check(statuses == ("ASSUMED", "ASSUMED"), "assumption status changed")
        elif kind == "assert":
            check(statuses in ((proof, proof), ("REFUTED", "REFUTED")), "assertion status changed")
            if statuses[0] == "REFUTED":
                replay(identifier, a, ".original", selected)
                replay(identifier, b, ".dual", dual)
                continue
        elif statuses == ("PROVED", "REFUTED"):
            frame = replay(identifier, a, ".original", dual, hit=True)
            check(frame == replay(identifier, b, ".dual", dual), "dual endpoint differs")
            outcomes[identifier] = ("hit", frame)
            continue
        else:
            check(statuses == (miss, proof), f"uncertified cover result {identifier} {statuses}")
            outcomes[identifier] = ("bounded miss", bound)
        check("trace" not in a and "trace" not in b, "stale witness")
        for prefix in (mode + ".original", mode + ".dual"):
            for suffix in ("_witness.vcd", "_counterexample.vcd"):
                check(not (out / (prefix + "." + identifier.removeprefix(ROOT) + suffix)).exists(),
                      "stale VCD")
    return outcomes


def gate(elf, source, top, bound, out, native_control=False):
    check(bound > 0 and re.fullmatch(NAME, top), "invalid bound or top")
    out.mkdir(parents=True)
    original, dual = out / "original.sv", out / "dual.sv"
    checksum = digest(elf)
    original.write_bytes(source.read_bytes())
    check(b"\r" not in original.read_bytes(), "expected LF line endings")
    text, kinds = twin(original.read_text(), top)
    dual.write_text(text)
    (out / "dual.diff").write_text(diff(original.read_text(), text))
    run = command_runner(elf, out, out)
    modes = [NATIVE] if native_control else [NATIVE, SLANG]
    models, reports, evidence = {}, {}, {}
    for variant, path in enumerate((original, dual)):
        baseline = None
        for mode in modes:
            details, model, props = inspect_model(run, elf, mode, path, top, kinds, variant, out, bound)
            models[mode, variant] = model
            reports[mode, variant] = props
            if baseline is None:
                baseline = details
            else:
                _, shapes = typed_differences(baseline[0], details[0], baseline[1])
                check(not shapes and model_output(baseline[1]) == model_output(details[1])
                      and baseline[2:] == details[2:], f"{path.name} frontend comparison failed")
        if not native_control:
            compare(run, out / path.stem, models[NATIVE, variant], models[SLANG, variant])

    for mode in modes:
        selected, full = models[mode, 0], models[mode, 1]
        # Only the added bad outputs differ between these two models.
        projected = copy.copy(full)
        projected.properties = {n: full.properties[n] for n in selected.properties}
        compare(run, out / (mode + ".model"), selected, projected)
        evidence[mode] = validate(out, mode, bound, kinds, selected, full,
                                  reports[mode, 0], reports[mode, 1])
    if not native_control:
        check(evidence[NATIVE] == evidence[SLANG], "cover endpoints differ across frontends")
    check(digest(elf) == checksum, "EBMC ELF changed")
    check_twin(original.read_text(), dual.read_text(), top)
    check(digest(original) == digest(source), "cover input changed")
    print("Native control only" if native_control else "Paired Boolean cover evidence")
    for name, (result, depth) in evidence[NATIVE].items():
        print(name, result, depth, sep="\t")
    return evidence[NATIVE]


def compare(run, out, a, b):
    out.mkdir()

    def logged(cmd, label, **kwargs):
        return run(cmd, out.name + "." + label, **kwargs)

    compare_aiger(a, b, logged, out, "yosys-abc", "aigtoaig")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ebmc", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--top", default="main")
    parser.add_argument("--bound", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native-control", action="store_true")
    args = parser.parse_args()
    gate(args.ebmc.resolve(), args.source.resolve(), args.top, args.bound,
         args.out.resolve(), args.native_control)
