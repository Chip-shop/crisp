#!/usr/bin/env python3
"""Run the Spec 55 differential gate inside the shared build scope."""
import argparse
from collections import Counter
import csv
import difflib
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
NATIVE, SLANG = "ebmc", "slang-strict"
MONITOR = "::buechi_state"
CAPTURE = "::buechi_capture"
FUNCTIONAL = ["--buechi", "--new-ic3"]
RAW_LIMITS = {"kind": "UNSUPPORTED: unsupported by k-induction",
              "pdr": "FAILURE: property not supported by new IC3 engine"}
SHAPE_CLASSES = {"declaration grouping", "SVA wrapper/cast"}
DECLARATION_FORMS = {"declarator grouping", "native-only raw decl type and scope",
                     "native-only parameter declaration items"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def without_locations(text):
    """Remove entire #source_location sub-ireps and symbol location lines."""
    result = []
    location_indent = None
    for line in text.splitlines():
        indent = len(line) - len(line.lstrip())
        if location_indent is not None and indent > location_indent:
            continue
        location_indent = None
        if line.lstrip().startswith("* #source_location:"):
            location_indent = indent
        elif not line.startswith("  location:"):
            result.append(line)
    return "\n".join(result)


def read_symbols(text):
    records = {}
    _, marker, text = text.partition("\nSymbols:\n")
    check(marker, "missing symbol table")
    fields = re.split(r"(?m)^  (\S+)\n(?=    type:  )", text)
    for name, record in zip(fields[1::2], fields[2::2]):
        typ, rest = record.split("\n    value: ", 1)
        value, flags = rest.split("\n  flags:", 1)
        check(name not in records, f"duplicate symbol: {name}")
        records[name] = (typ.rstrip("\n"), value.rstrip("\n"), flags.rstrip("\n"))
    check(records, "empty symbol table")
    return records


def typed_differences(native, slang, hierarchy):
    excluded = []
    unselected = []
    modules = lambda table: {
        name for name, (typ, _, _) in table.items()
        if typ.splitlines()[0] == "    type:  module"
    }
    typed_modules = modules(native)
    check(typed_modules == modules(slang), "typed module record sets differ")
    _, root, tree = hierarchy.partition("\n$root:\n")
    check(root, "missing native module hierarchy")
    selected = {}
    references = {}
    per_path_modules = set()
    for line in tree.splitlines():
        if not line.startswith("  "):
            continue
        definition, path = line.split()
        selected.setdefault(definition, []).append(path)
        instance = native.get(f"Verilog::$root.{path}")
        if instance and instance[0] == "    type:  verilog_module_instance":
            fields = re.findall(r"(?m)^      \* module: (\S+)$", instance[1])
            if len(fields) == 1:
                references[path] = fields[0]
                if fields[0] != f"Verilog::{definition}":
                    per_path_modules.add(fields[0])
    check(selected, "empty native module hierarchy")
    symbols = native.copy()
    for name, (typ, _, _) in native.items():
        if name.startswith("Verilog::") and name.endswith("$source") and (
            typ.splitlines()[0] == "    type:  module_source"
            and re.search(r"(?m)^ +\* module_source: verilog_module$", typ)
        ):
            paired = name.removesuffix("$source")
            definition = paired.removeprefix("Verilog::")
            if paired in typed_modules:
                excluded.append(name)
            elif definition in selected:
                for path in selected[definition]:
                    module = references.get(path)
                    check(module == f"Verilog::$root.{path}$module" and module in typed_modules,
                          f"unpaired selected parser source record: {name} at {path}")
                    for table in (native, slang):
                        stored = re.search(r"(?:^| )base_name=(\S+)", table[module][2])
                        check(stored and stored[1] == definition,
                              f"wrong definition name on {module} for {name} at {path}")
                excluded.append(name)
            else:
                check(paired not in native, f"nonmodule source pair: {name}")
                unselected.append(name)
            del symbols[name]
    print(f"Excluded parser source records ({len(excluded)}): {', '.join(excluded)}")
    print(f"Excluded unselected definitions ({len(unselected)}): {', '.join(unselected)}")
    check(not any(name.endswith("$source") or re.search(
        r"(?m)(^    type:  module_source$|^ +\* module_source:)",
        typ,
    ) for name, (typ, _, _) in slang.items()), "parser source record in slang IR")
    check(symbols and symbols.keys() == slang.keys(),
          f"typed symbol sets differ: {sorted(symbols.keys() ^ slang.keys())}")
    properties = []
    differences = []
    for name, (typ, value, flags) in symbols.items():
        s_type, s_value, s_flags = slang[name]
        check((typ, flags) == (s_type, s_flags),
              f"type, flag or annotation difference on {name}:\n"
              + diff(typ + flags, s_type + s_flags))
        if value != s_value:
            check(
                name in typed_modules and name not in per_path_modules and name != "Verilog::$root",
                f"opaque symbol value differs on {name}:\n" + diff(value, s_value),
            )
            check(declaration_shape(value, name, symbols) == declaration_shape(s_value, name),
                  f"module-value typed payload or attached annotations differ on {name}:\n"
                  + diff(value, s_value))
            differences.append(f"{name}:\n" + diff(value, s_value))
        if " property " in flags:
            properties.append(name)
    return properties, differences


def positional_children(text, indent):
    parts = re.split(rf"(?m)^{indent}\d+: ([^\n]*)$", text)
    return parts[0], list(zip(parts[1::2], parts[2::2]))


def declaration_shape(value, module, native_symbols=None):
    """Prove that the complete normalized diff belongs to the M0 pin class.

    Declaration groups may split, but their typed declarators (including each
    annotation at its original attachment) and executable items stay exact.
    """
    head, items = positional_children(value, "      ")
    entries = [head]
    for kind, body in items:
        if kind in ("parameter_decl", "local_parameter_decl") and native_symbols is not None:
            # Native retains source parameter syntax after elaboration. Only
            # these pure declarations with already-compared macros may vanish.
            _, params = positional_children(body, "          ")
            check(params and not re.search(r"(?m)^ +\* #", body),
                  "unexpected annotated parameter declaration")
            for tag, param in params:
                name = re.search(r"(?m)^              \* base_name: ([^\n]*)$", param)
                check(tag == "parameter" and name, "not a pure parameter declaration")
                full = f"Verilog::$root.{module.removeprefix('Verilog::')}.{name[1]}"
                record = native_symbols.get(full)
                check(record and " macro " in record[2], f"unpaired evaluated parameter: {full}")
            continue
        if kind != "decl":
            entries.append((kind, body))
            continue

        header, declarators = positional_children(body, "          ")
        decl_class = re.search(r"(?m)^          \* class: ([^\n]*)$", header)
        check(decl_class and declarators, "incomplete typed declaration")
        raw_type = header.replace(decl_class[0], "", 1).strip("\n")
        if raw_type:
            check(
                native_symbols is not None
                and raw_type.startswith("          * type:")
                and not re.search(r"(?m)(^          (?=\S)(?!\* type:)|^ +\* #)", raw_type),
                "unexpected data or annotation in raw declaration type",
            )
        for tag, declarator in declarators:
            check(tag == "declarator", "unexpected declaration child")
            if native_symbols is not None:
                scopes = list(re.finditer(
                    r"(?m)^              \* scope: [^\n]*(?:\n|$)", declarator,
                ))
                check(len(scopes) <= 1, "multiple raw declarator scopes")
                if scopes:
                    scope = scopes[0]
                    tail = declarator[scope.end():]
                    check(not re.match(r" {15,}\S", tail.lstrip("\n")),
                          "raw declarator scope has a child")
                    declarator = declarator[:scope.start()] + tail
            entries.append(("decl", decl_class[1], declarator.rstrip("\n")))
    return entries


def model_output(text):
    return re.sub(
        r"(?m)^(?:EBMC version .*|Converting|Type-checking Verilog::.*)(?:\n|$)",
        "", without_locations(text),
    )


def result_lines(text):
    return [line for line in text.splitlines() if line.startswith("[")]


def check_automatic_local(out, mode, result, props):
    follow, stable = ("Verilog::$root.main." + name for name in ("follow", "stable"))
    check({key: p["status"] for key, p in props.items()} ==
          {follow: "PROVED up to bound 20", stable: "REFUTED"}
          and result_lines(result.stdout) == [
              "[main.follow] always main.y == main.a: PROVED up to bound 20",
              "[main.stable] always (##1 $stable(main.y)): REFUTED"],
          f"verdict diff: {mode} returned incorrect automatic-local verdicts")
    check(not props[follow].get("trace")
          and not (out / f"{mode}.bmc.main.follow_counterexample.vcd").exists()
          and (out / f"{mode}.bmc.main.stable_counterexample.vcd").stat().st_size > 0,
          f"{mode}: stale or missing automatic-local witness")
    previous = None
    for frame, state in enumerate(props[stable].get("trace", {}).get("states", [])):
        values = {item.get("lhs"): item.get("value", "") for item in state}
        a, y = values.get("main.a", ""), values.get("main.y", "")
        current = int(a) if a == y and re.fullmatch(r"[0-9]+", a) and int(a) < 256 else None
        if previous is not None and current is not None and previous != current:
            print(f"{mode} frames {frame-1},{frame} with y == a at {previous},{current}")
            return
        previous = current
    raise ValueError(f"{mode}: missing adjacent samples where y follows changing a")


def diff(native, slang):
    return "\n".join(difflib.unified_diff(
        native.splitlines(), slang.splitlines(), NATIVE, SLANG, lineterm="",
    ))


def variable_map(text):
    names, entries = {}, {}
    for name, current, nxt, kind in re.findall(
        r"(?m)^  (\S+?)=(\S+)->(\S+) \((wire|latch|input|output)\)$", text
    ):
        check(name not in entries, f"duplicate varmap entry {name}")
        entries[name] = current, nxt, kind
        # Outputs have their own AIGER names. Keep them as replay evidence
        # without changing the ABC input or latch labels.
        if kind != "output" and name.startswith("Verilog::") and current.isdecimal():
            names.setdefault(2 * (int(current) + 1), []).append(name)
    return {lit: "/".join(sorted(ids)) for lit, ids in names.items()}, entries


def observed_wires(varmap, probes, top):
    names = {}
    wanted = {f"Verilog::$root.{top}.{probe}" for probe in probes}
    for name, value in re.findall(r"(?m)^  (Verilog::[^=]+)=([^-> ]+)", varmap):
        if name.split("[")[0] not in wanted:
            continue
        if value in ("false", "true"):
            literal = int(value == "true")
        else:
            literal = 2 * (int(value.lstrip("!")) + 1) + value.startswith("!")
        names[name] = literal
    return names


def array_value(signal):
    """EBMC prints array operands in storage order, low word first."""
    shape = re.fullmatch(
        r"(?:un)?packed array \[(\d+)\] of (?:bool|(?:signed )?\[(-?\d+):(-?\d+)\])",
        signal["lhs_type"],
    )
    text = signal["value"].strip()
    check(shape and text.startswith("{") and text.endswith("}"),
          f"unsupported array witness for {signal['identifier']}")
    count = int(shape[1])
    width = abs(int(shape[2]) - int(shape[3])) + 1 if shape[2] else 1
    words = text[1:-1].split(",")
    check(count == len(words), "wrong array word count")
    result = []
    for word in words:
        word = word.strip()
        if not shape[2]:
            check(word in ("0", "1", "true", "false"), "invalid Boolean array word")
            result.append("1" if word in ("1", "true") else "0")
            continue
        digits = re.fullmatch(r"(\d+)'s?[bB]([01]+)", word)
        check(digits and int(digits[1]) == len(digits[2]) == width, "invalid array word")
        result.append(digits[2])
    return f"{count * width}'b" + "".join(reversed(result))


def check_labels(text, assertions, assumptions):
    symbols = text.partition("\nc\n")[0].splitlines()
    for prefix, names in (("b", assertions), ("c", assumptions)):
        labels = [line for line in symbols if line.startswith(prefix)]
        check(labels == [f"{prefix}{i} {n}" for i, n in enumerate(names)],
              f"AIGER {prefix} labels differ")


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


class Aag:
    def __init__(self, file, varmap, probes, top, identical_export=False):
        lines = iter(file.read_text().splitlines())
        header = next(lines).split()
        check(header[0] == "aag", "expected EBMC's ASCII AIGER")
        values = list(map(int, header[1:])) + [0] * (10 - len(header))
        self.maximum, i, l, o, a, b, c, j, f = values
        check(not (j or f), "unexpected justice/fairness in M0 AIGER")
        self.inputs = [int(next(lines)) for _ in range(i)]
        self.latches = [tuple(map(int, next(lines).split())) for _ in range(l)]
        self.ordinary = [int(next(lines)) for _ in range(o)]
        self.bad = [int(next(lines)) for _ in range(b)]
        self.constraints = [int(next(lines)) for _ in range(c)]
        self.gates = [tuple(map(int, next(lines).split())) for _ in range(a)]
        symbols = {}
        for line in lines:
            if line == "c":
                break
            key, sep, name = line.partition(" ")
            if sep:
                check(key not in symbols, f"duplicate AIGER symbol {key}")
                symbols[key] = name

        def named(prefix, signals, fallback=lambda _signal: None):
            result = {}
            for index, signal in enumerate(signals):
                name = symbols.get(f"{prefix}{index}")
                if name is None:
                    name = fallback(signal)
                check(name and name not in result, f"unnamed or duplicate AIGER {prefix}{index}")
                result[name] = signal
            return result

        names, self.varmap = variable_map(varmap)
        self.history = self.history_latches(names)
        self.monitors = {}
        self.capture = {}
        self.capture_wires = {}
        self.capture_owner = None
        self.states = named("l", self.latches, lambda row: names.get(row[0]))
        for name, (lit, *_) in self.states.items():
            if lit in self.history or "ebmc::" in name:
                check(lit in self.history and names[lit] == name, "history label mismatch")
        self.outputs = named("o", self.ordinary)
        for name, literal in observed_wires(varmap, probes, top).items():
            self.outputs[f"observe:{name}"] = literal
        self.properties = named("b", self.bad)

        # An unnamed nondeterministic bit erased by a net driver has no HDL
        # signal to pair. Give it an ordinal only when it cannot reach any
        # observed output, constraint, or next-state function.
        gates = {out: (left, right) for out, left, right in self.gates}
        pending = [
            *self.outputs.values(), *self.bad, *self.constraints,
            *(row[1] for row in self.latches),
        ]
        reachable = set()
        while pending:
            literal = pending.pop() & ~1
            if literal not in reachable:
                reachable.add(literal)
                pending.extend(gates.get(literal, ()))
        unused = iter(f"$unused-nondet.{i}" for i in range(len(self.inputs)))
        self.anonymous = []

        def input_label(literal):
            if literal in names:
                return names[literal]
            if literal not in reachable:
                return next(unused)
            # Byte identity fixes both the function and the literal order.
            # Never guess a pairing between different AIGER exports.
            if identical_export:
                self.anonymous.append(literal)
                return f"$identical-aiger-input.{literal}"
            return None

        self.inputs = named("i", self.inputs, input_label)
        self.identical_pairings = len(self.anonymous)
        self.required = {lit for lit in self.inputs.values() if lit in reachable}

    def history_latches(self, names):
        """EBMC does not emit AIGER l-labels for instrumented history."""
        rows = {r[0]: r for r in self.latches}
        history, lanes, groups = {}, {}, {}
        for name, (current, nxt, kind) in self.varmap.items():
            if not name.startswith("ebmc::"):
                continue
            word, bit = bit_name(name)
            match = re.fullmatch(r"ebmc::\$past([1-9]\d*)@([1-9]\d*)", word)
            check(match and name in (word, f"{word}[{bit}]") and kind == "latch"
                  and current.isdecimal() and re.fullmatch(r"!?\d+", nxt),
                  f"invalid history bit {name}")
            lit = 2 * (int(current) + 1)
            successor = 2 * (int(nxt.lstrip("!")) + 1) + nxt.startswith("!")
            check(rows.get(lit) in ((lit, successor), (lit, successor, 0))
                  and lit not in names, f"history latch mismatch {name}")
            names[lit] = name
            depth = int(match[2])
            check(groups.setdefault(match[1], word) == word, f"ambiguous history ID {word}")
            lanes.setdefault(word, []).append(bit)
            history[lit] = (word, bit, depth, successor)
        if history:
            check(len(rows) == len(self.latches), "duplicate latch literal")
            ordinary = set(self.inputs) | rows.keys() | {g[0] for g in self.gates}
            ordinary.difference_update(history)
            for word, bits in lanes.items():
                check(sorted(bits) == list(range(len(bits))) and
                      (word not in self.varmap or bits == [0]), f"incomplete history {word}")
            parents = {}
            for word, bit, depth, successor in history.values():
                if depth == 1:
                    check((successor & ~1) in ordinary, "invalid first history step")
                else:
                    prev = history.get(successor)
                    check(prev and prev[1:3] == (bit, depth - 1) and
                          parents.setdefault(word, prev[0]) == prev[0] and
                          len(lanes[word]) == len(lanes[prev[0]]), f"broken history chain {word}")
        return history

    def bind_monitors(self, aag, raw_map, assertions, assumptions, *, capture_owner=None,
                      local_names=frozenset()):
        """Check every physical input and latch before reconstructing a safety monitor."""
        check_labels(aag, assertions, assumptions)
        check(assertions and list(self.properties) == assertions and
              len(self.constraints) == len(assumptions) and not self.outputs,
              "wrong monitor outputs")
        _, raw = variable_map(raw_map)
        if capture_owner is not None:
            check(capture_owner in assertions and len(assertions) >= 2, "missing capture or invariant")
            self.bind_capture(capture_owner, raw, local_names)
        check(not self.history and not self.anonymous and
              all(len(row) == 2 or (len(row) == 3 and row[2] in (0, 1)) or
                  row[0] in self.capture for row in self.latches), "nondeterministic monitor model")
        ordinary = {n: k for n, (_, _, k) in self.varmap.items()
                    if MONITOR not in n and not (self.capture and CAPTURE in n)}
        check(ordinary == {n: k for n, (_, _, k) in raw.items()} and
              all(re.fullmatch(r"Verilog::\$root\.[^:/]+", n) or
                  (self.capture and re.fullmatch(r"convert::input\d+", n)) for n in raw),
              "monitor changed ordinary signals")
        inputs, latches, lanes = {}, set(), {}
        for name, (cur, nxt, kind) in self.varmap.items():
            word, bit = bit_name(name)
            if kind == "wire" and name in raw:
                continue
            check(cur.isdecimal(), f"invalid monitor map entry {name}")
            lit = 2 * (int(cur) + 1)
            if kind == "input" and name in raw:
                label = f"{word}[{bit}]"
                check(label not in inputs and nxt == "false", f"ambiguous input {name}")
                inputs[label] = lit
                continue
            check(kind == "latch" and name in self.states and lit not in latches,
                  f"unknown monitor latch {name}")
            check(re.fullmatch(r"true|false|!?\d+", nxt), f"invalid next literal {name}")
            successor = (int(nxt == "true") if nxt in ("true", "false") else
                         2 * (int(nxt.lstrip("!")) + 1) + nxt.startswith("!"))
            check(self.states[name][:2] == (lit, successor), f"monitor latch mismatch {name}")
            latches.add(lit)
            if name not in raw and lit not in self.capture:
                check(word.endswith(MONITOR) and word[:-len(MONITOR)] in assertions + assumptions
                      and name in (word, f"{word}[{bit}]"), f"unowned monitor {name}")
                lanes.setdefault(word, []).append(bit)
                self.monitors[lit] = (name, successor)
        check(self.monitors and inputs == self.inputs and len(latches) == len(self.latches)
              and len(set(inputs.values()) | latches) == len(inputs) + len(latches),
              "incomplete or aliased monitor interface")
        for word, bits in lanes.items():
            check(sorted(bits) == list(range(len(bits))) and
                  (word not in self.varmap or bits == [0]), f"incomplete monitor {word}")

    def bind_capture(self, owner, raw, local_names):
        """One fixed, universally quantified word for one assertion only."""
        self.capture_owner = owner
        word = owner + CAPTURE
        for name, row in self.states.items():
            if CAPTURE not in name:
                continue
            base, index = bit_name(name)
            check(base == word and name in (word, f"{word}[{index}]") and
                  row == (row[0],) * 3, "invalid capture latch")
            self.capture[row[0]] = index
        size = len(self.capture)
        check(1 <= size <= 4 and sorted(self.capture.values()) == list(range(size))
              and (word in self.states) == (size == 1), "invalid capture lanes")
        check(set(Counter(bit_name(n)[0] for n in local_names).values()) == {size},
              "capture width differs from a declared local")

        # Declaration-only locals appear as undriven wires. Require the same
        # positive alias on both maps and no use anywhere in the exported AAG.
        edges = {lhs: (a, b) for lhs, a, b in self.gates}
        edges.update((lit, (nxt,)) for lit, nxt, *_ in self.latches)
        used = {x & ~1 for args in edges.values() for x in args} | self.required

        def aliases(table):
            users = Counter(int(cur.lstrip("!")) for cur, _, _ in table.values()
                            if cur.lstrip("!").isdecimal())
            result = {}
            for name, (cur, nxt, kind) in table.items():
                if not name.startswith("convert::"):
                    continue
                check(kind == "input" and cur.isdecimal() and nxt == "false", "bad generated input")
                wires = [n for n, entry in table.items() if entry == (cur, "false", "wire")]
                check(len(wires) == 1 and users[int(cur)] == 2, "ambiguous declaration wire")
                result[name] = wires[0]
            check(len(result) == len(local_names) and set(result.values()) == local_names,
                  "incomplete or invalid declaration lanes")
            return result

        dead = aliases(self.varmap)
        check(dead == aliases(raw), "changed declaration aliases")
        for n in dead:
            check(self.inputs.get(n + "[0]") not in used, "reachable declaration input")
        for name, (cur, nxt, kind) in self.varmap.items():
            if kind == "wire" and name not in dead.values():
                check(nxt == "false" and re.fullmatch(r"true|false|!?\d+", cur), "bad visible wire")
                self.capture_wires[name] = (int(cur == "true") if cur in ("true", "false") else
                                            2 * (int(cur.lstrip("!")) + 1) + cur.startswith("!"))

        def cone(roots):
            seen, pending = set(), list(roots)
            while pending:
                node = pending.pop() & ~1
                if node not in seen:
                    seen.add(node)
                    pending.extend(edges.get(node, ()))
            return seen.intersection(self.capture)

        other = [b for n, b in self.properties.items() if n != owner]
        other += [row[1] for n, row in self.states.items()
                  if row[0] not in self.capture and bit_name(n)[0] != owner + MONITOR]
        check(cone([self.properties[owner]]) == self.capture.keys() and
              not cone(other + self.constraints + list(self.capture_wires.values())),
              "wrong capture dependency")

    def resets(self):
        return {
            name: (row[2] if len(row) == 3 and row[2] != row[0] else "free"
                   if len(row) == 3 else 0)
            for name, row in self.states.items()
        }

    def equivalent_interface(self, other):
        for key in ("inputs", "states", "outputs", "properties"):
            left, right = getattr(self, key), getattr(other, key)
            check(left.keys() == right.keys(), f"AIGER {key} differ: {left.keys() ^ right.keys()}")
        check(self.resets() == other.resets(), "AIGER initialization differs")
        check(self.monitors == other.monitors, "monitor state numbering differs")
        check(self.capture == other.capture and self.capture_owner == other.capture_owner,
              "capture state numbering differs")
        check(len(self.constraints) == len(other.constraints), "AIGER constraint counts differ")

    def save_for_abc(self, file, opened):
        def ordered(table):
            return [v for _, v in sorted(table.items())]

        inputs = ordered(self.inputs)
        latches = ordered(self.states)
        outputs = ordered(self.outputs) + ordered(self.properties) + self.constraints
        outputs += [row[0] for row in latches]
        # Expose constraints and bad signals to ABC, which otherwise may not
        # compare every AIGER 1.9 section. For free initial states also compare
        # the open one-step relation for every named current-state value.
        if opened:
            inputs += [row[0] for row in latches]
            outputs += [row[1] for row in latches]
            latches = []
        check(outputs, "AIGER comparison would be vacuous")
        rows = [
            f"aag {self.maximum} {len(inputs)} {len(latches)} {len(outputs)} {len(self.gates)}",
            *map(str, inputs),
            *(" ".join(map(str, row)) for row in latches),
            *map(str, outputs),
            *(" ".join(map(str, row)) for row in self.gates),
            *(f"i{i} in{i}" for i in range(len(inputs))),
            *(f"o{i} out{i}" for i in range(len(outputs))),
        ]
        file.write_text("\n".join(rows) + "\n")

    def undriven_aliases(self, indices):
        """Verify each physical bit of a free, constant-mode undriven range."""
        held, covered, groups = {}, set(), set()
        latches = {row[0]: (name.split("/"), row) for name, row in self.states.items()}
        for name, (current, nxt, kind) in self.varmap.items():
            if "::undriven_" not in name:
                continue
            hidden, bit = bit_name(name)
            match = re.fullmatch(r"(Verilog::\$root\.[^:/]+)::undriven_(0|[1-9]\d*)", hidden)
            check(match and name in (hidden, f"{hidden}[{bit}]") and kind == "latch"
                  and current.isdecimal() and nxt == current,
                  f"invalid undriven latch {name}")
            word, offset = match[1], int(match[2])
            index = offset + bit
            wire = word if index == 0 and word in self.varmap else f"{word}[{index}]"
            lit = 2 * (int(current) + 1)
            labels, row = latches.get(lit, ([], ()))
            check(row == (lit, lit, lit) and name in labels and wire in labels
                  and self.varmap.get(wire) == (current, "false", "wire"),
                  f"unmatched undriven bit {name}")
            check(lit not in held and (word, index) not in covered,
                  f"overlapping undriven range {name}")
            groups.add(hidden)
            held[lit] = name
            covered.add((word, index))
        for group in groups:
            check(len(indices[group]) == max(indices[group]) + 1
                  and (group not in self.varmap or indices[group] == {0}), f"incomplete range {group}")
        for lit, (labels, row) in latches.items():
            # Losing even the last bit of a range must not turn an unlabeled
            # state into a plain wire sample.
            kinds = {self.varmap[n][2] for n in labels if n in self.varmap}
            if row == (lit, lit, lit) and "wire" in kinds:
                check("latch" in kinds, "missing variable-map latch")
        return held

    def bind_held_outputs(self, held, bindings, constants):
        # A scalar output has a [0] suffix only in the AIGER symbol table.
        actual = {n: lit for n, lit in self.outputs.items() if not n.startswith("observe:")}
        expected = {}
        for name, (current, nxt, kind) in self.varmap.items():
            if kind != "output":
                continue
            word, index = bit_name(name)
            label = f"{word}[{index}]"
            check(label not in expected and nxt == "false", f"ambiguous output {label}")
            if current in ("false", "true"):
                literal = int(current == "true")
            else:
                literal = 2 * (int(current.lstrip("!")) + 1) + current.startswith("!")
            expected[label] = literal
        words = {bit_name(n)[0] for table in (actual, expected)
                 for n, lit in table.items() if (lit & ~1) in held}
        for label in actual.keys() | expected.keys():
            word, index = bit_name(label)
            if word not in words:
                continue
            lit = expected.get(label)
            check(lit is not None and actual.get(label) == lit
                  and re.fullmatch(r"Verilog::\$root\.[^:]+", word),
                  f"undriven output mismatch {label}")
            if lit <= 1:
                constants[word, index] = lit
            else:
                check(lit in held, f"unsupported mixed output {label}")
                bindings[lit].append(label)

    def replay_bindings(self):
        """Keep the ABC interface intact. Map physical bits to recorded HDL samples."""
        wires, indices, constants, inverted = {}, {}, {}, {}
        for name, (current, nxt, kind) in self.varmap.items():
            # Include constants and inverted bits when sizing a sparse input.
            signal, index = bit_name(name)
            indices.setdefault(signal, set()).add(index)
            if kind == "wire" and nxt == "false" and re.fullmatch(r"Verilog::\$root\.[^:]+", name):
                if current.isdecimal():
                    wires.setdefault(2 * (int(current) + 1), []).append(name)
                elif current in ("true", "false"):
                    constants[signal, index] = int(current == "true")
                elif current.startswith("!"):
                    inverted[signal, index] = 2 * (int(current[1:]) + 1)

        bindings, generated_bits = {}, set()
        for name, lit in self.inputs.items():
            ordinary = self.capture and not (name.startswith("convert::") or name.endswith(".clk[0]"))
            if (lit not in self.required and not ordinary) or lit in self.anonymous:
                continue
            generated = re.fullmatch(r"(convert::input\d+)\[0\]", name)
            if generated:
                check(self.varmap.get(generated[1]) == (str(lit // 2 - 1), "false", "input")
                      and lit in wires, f"unmapped generated input {name}")
                bindings[lit] = wires[lit]
                generated_bits.add(lit)
            else:
                bindings[lit] = name.split("/")

        held = self.undriven_aliases(indices)
        charge = None
        for name, row in self.states.items():
            hidden = re.fullmatch(r"(Verilog::\$root\.[^:]+)::charge", name)
            if row[0] in held:
                # Only the exact hidden state is absent from the witness.
                bindings[row[0]] = [n for n in name.split("/") if n != held[row[0]]]
                check(all(re.fullmatch(r"Verilog::\$root\.[^:]+", n) for n in bindings[row[0]]),
                      "unknown hidden latch alias")
            elif hidden:
                q = hidden[1]
                check(charge is None and indices.get(q) == {0} and q in bindings.get(row[1], ())
                      and q in wires.get(row[1], ())
                      and self.varmap.get(name) == (str(row[0] // 2 - 1), str(row[1] // 2 - 1), "latch"),
                      f"unsupported charge latch {name}")
                charge = name
            else:
                # Generated drive-plane wires can share the current literal of
                # a named latch. They are not extra HDL state variables.
                bindings[row[0]] = [n for n in name.split("/") if not (
                    re.fullmatch(r"Verilog::\$root\.[^:]+::drive\[\d+\]", n)
                    and self.varmap.get(n) == (str(row[0] // 2 - 1), "false", "wire")
                )]
        if held:
            self.bind_held_outputs(held, bindings, constants)
            for lit in held:
                check(set(wires[lit]) <= set(bindings[lit]), "missing undriven wire alias")
        for lit in self.capture:
            del bindings[lit]
        widths = {}
        for aliases in bindings.values():
            check(aliases, "missing named replay signal")
            for name in aliases:
                signal, index = bit_name(name)
                widths[signal] = max(widths.get(signal, 0), index + 1)
        for name in self.capture_wires:
            word, index = bit_name(name)
            widths[word] = max(widths.get(word, 0), index + 1)
        for signal in widths.keys() & indices.keys():
            bits = indices[signal]
            check(len(bits) == max(bits) + 1 and widths[signal] <= len(bits),
                  f"incomplete variable map for {signal}")
            widths[signal] = len(bits)
        for (signal, index), lit in inverted.items():
            check((bool(self.capture) or signal not in widths)
                  and lit not in generated_bits and lit not in held,
                  f"inverted driver alias {signal}[{index}]")
        return bindings, widths, charge, constants, held

    def replay(self, identifier, trace, vcd, *, concrete=False, word_bmc=False, stdout=""):
        states = trace.get("states", [])
        check(identifier in self.properties and states, f"incomplete trace: {identifier}")
        arrays = any("array [" in s.get("lhs_type", "") for state in states for s in state)
        loop = trace.get("loop_start")
        endpoint = len(states) - 1
        bindings, widths, charge, constants, held = self.replay_bindings()
        history = {word for word, *_ in self.history.values()}
        derive = {lit: row[3] for lit, row in self.history.items()} if word_bmc else {}
        monitors = {bit_name(name)[0] for name, _ in self.monitors.values()}
        if monitors and not any(MONITOR in s["identifier"] for frame in states for s in frame):
            derive = {lit: nxt for lit, (_, nxt) in self.monitors.items()}
        if history or monitors:
            check(vcd is not None, "missing witness VCD")
            certificate(stdout, identifier.removeprefix("Verilog::$root."), trace, vcd, endpoint)
            check(not self.anonymous and not charge, "ambiguous history inputs")
            if derive:
                for lit in derive:
                    del bindings[lit]
        if held or history or monitors:
            concrete = True
        drivers = charge or any(n.startswith("convert::input") for n in self.inputs)

        resets = self.resets()
        free = {bit_name(alias)[0] for n, reset in resets.items() if reset == "free"
                for alias in bindings.get(self.states[n][0], ())}

        def sample(signal, values, initial):
            item = values.get(signal, {})
            check(isinstance(item.get("value"), str), f"missing witness signal or value {signal}")
            value = item["value"]
            width = widths[signal]
            if "vcd_width" in item:
                check(item["vcd_width"] == width and (width == 1 or "'" in value),
                      f"wrong VCD width for {signal}")
            if "array [" in item.get("lhs_type", ""):
                value = array_value(item)
            if value == "":
                check(not concrete and initial and signal in free and not arrays and not drivers,
                      f"empty witness value {signal}")
                return 0
            if value in ("true", "false"):
                check(width == 1, f"invalid Boolean width for {signal}")
                return int(value == "true")
            if re.fullmatch(r"-?\d+", value):
                number = int(value)
                signed = item.get("lhs_type", "").startswith("signed ")
                limit = 1 << (width - int(signed))
                check((-limit if signed else 0) <= number < limit,
                      f"out-of-width witness value {signal}={value}")
                return number % (1 << width)
            m = re.fullmatch(r"(\d+)'s?[bB]([01_]+)", value)
            check(m and int(m[1]) == len(m[2].replace("_", "")) == width,
                  f"unsupported witness value {signal}={value!r}")
            return int(m[2].replace("_", ""), 2)

        check(len(self.anonymous) <= 8, "too many anonymous AIGER inputs to replay")

        sources = {bit_name(name)[0] for names in bindings.values() for name in names}
        sources.update(bit_name(n)[0] for n in self.capture_wires)

        def snapshot(state, initial=False):
            values = {s["identifier"]: s for s in state}
            check(len(values) == len(state), "duplicate witness signal")
            if self.capture:
                check(not any(CAPTURE in n for n in values), "unexpected capture sample")
            if monitors:
                check({s for s in values if MONITOR in s} == (set() if derive else monitors),
                      "unexpected or incomplete monitor samples")
            if history:
                expected = set() if derive else history
                check({s for s in values if s.startswith("ebmc::")} == expected,
                      "unexpected or incomplete history samples")
            words = {signal: sample(signal, values, initial) for signal in sources}
            for (signal, index), bit in constants.items():
                if signal in words:
                    check((words[signal] >> index) & 1 == bit, f"wrong constant bit in {signal}")
            return words

        samples = [snapshot(state, i == 0) for i, state in enumerate(states)]
        check(loop is None or (type(loop) is int and vcd is not None), "invalid witness loop")
        check(not concrete or vcd is not None, "missing concrete witness VCD")
        frames = []
        if vcd is not None:
            frames = vcd_states(vcd, loop, endpoint if concrete else None,
                                history if not derive else (), monitors if not derive else (),
                                capture=bool(self.capture))
        if loop is not None or concrete:
            check(not arrays, "array lasso replay requires VCD word ordering")
            full = list(map(snapshot, frames))
            check(full[:len(samples)] == samples, "JSON and VCD witness prefixes differ")
            samples = full
            if loop is not None:
                check(0 <= loop < len(samples) - 1, "witness loop is incomplete")

        snapshots = []
        for words in samples:
            fixed = {}
            for lit, aliases in bindings.items():
                bits = {(words[s] >> i) & 1 for s, i in map(bit_name, aliases)}
                check(len(bits) == 1, f"inconsistent aliases {aliases}")
                fixed[lit] = bits.pop()
            snapshots.append(fixed)

        if self.capture:
            self.replay_capture(identifier, snapshots, samples, endpoint, loop)
            return

        # Reconstruct only omitted instrumentation from the exported reset
        # and the preceding frame's simultaneous next-state functions.
        if derive:
            snapshots[0].update({row[0]: resets[n] for n, row in self.states.items()
                                 if row[0] in derive})
        for name, reset in resets.items():
            if name != charge:
                check(reset == "free" or reset == snapshots[0][self.states[name][0]],
                      f"witness reset mismatch on {name}")

        # The hidden trireg latch is not a fresh input. Its only possible
        # freedom is at reset. Thereafter its value is the preceding q.
        initial = [{}]
        if charge:
            latch, q = self.states[charge][:2]
            for frame in range(1, len(snapshots)):
                snapshots[frame][latch] = snapshots[frame - 1][q]
            initial = [{latch: bit} for bit in (0, 1)
                       if resets[charge] in ("free", bit)
                       and (loop != 0 or snapshots[-1][latch] == bit)]

        gates = {out: (left, right) for out, left, right in self.gates}

        def value(lit):
            plain = lit & ~1
            if plain not in env:
                left, right = gates[plain]
                env[plain] = value(left) & value(right)
            return env[plain] ^ (lit & 1)

        for frame, fixed in enumerate(snapshots):
            choices = range(1 << len(self.anonymous))
            for reset, choice in product(initial if frame == 0 else [{}], choices):
                env = {0: 0, **fixed, **reset}
                env.update({lit: (choice >> i) & 1 for i, lit in enumerate(self.anonymous)})
                if not all(value(c) for c in self.constraints):
                    continue
                if derive and frame + 1 < len(snapshots):
                    snapshots[frame + 1].update(
                        (lit, value(nxt)) for lit, nxt in derive.items())
                if frame + 1 < len(snapshots) and any(
                    value(row[1]) != snapshots[frame + 1][row[0]] for row in self.states.values()
                ):
                    continue
                if monitors and frame < endpoint:
                    check(not value(self.properties[identifier]), "monitor failed before certified frame")
                if frame == endpoint and not value(self.properties[identifier]):
                    continue
                fixed.update(reset)
                break
            else:
                check(frame != endpoint, f"witness does not refute {identifier}")
                raise ValueError(f"no consistent witness transition at frame {frame}")
        if loop is not None:
            check(all(snapshots[-1][row[0]] == snapshots[loop][row[0]]
                      for row in self.states.values()), "witness loop does not close")

    def replay_capture(self, identifier, snapshots, samples, endpoint, loop):
        """Find the earliest bad frame over all fixed words on this ordinary trace."""
        check(identifier == self.capture_owner, "unexpected capture witness")
        accepted = False
        for word in range(1 << len(self.capture)):
            state = {lit: (word >> self.capture[lit]) & 1 if lit in self.capture
                     else (reset[0] if reset else 0) for lit, _, *reset in self.latches}
            valid = True
            for frame, fixed in enumerate(snapshots):
                if frame == loop:
                    start = state
                # Supplied monitor samples can disqualify a completion, but
                # cannot conceal an earlier failure under another word.
                for lit, bit in state.items():
                    if lit in fixed and fixed[lit] != bit:
                        check(lit in self.monitors, "capture witness reset or transition mismatch")
                        valid = False
                env = {0: 0, **fixed, **state}

                def value(lit):
                    check((lit & ~1) in env, "unbound capture literal")
                    return env[lit & ~1] ^ (lit & 1)

                for lhs, x, y in self.gates:
                    env[lhs] = value(x) & value(y)
                for name, lit in self.capture_wires.items():
                    signal, index = bit_name(name)
                    check(value(lit) == (samples[frame][signal] >> index) & 1,
                          f"wrong capture wire {name}")
                check(all(value(c) for c in self.constraints), "capture constraint failure")
                bad = value(self.properties[identifier])
                check(not bad or frame >= endpoint, "capture failed before certified frame")
                if frame == endpoint:
                    valid &= bool(bad)
                if frame == len(snapshots) - 1 and loop is not None:
                    valid &= state == start
                state = {lit: value(nxt) for lit, nxt, *_ in self.latches}
            accepted |= valid
        check(accepted, "no fixed capture word satisfies the full witness")


def bit_name(name):
    match = re.fullmatch(r"(.+?)\[(\d+)\]", name)
    return (match[1], int(match[2])) if match else (name, 0)


def vcd_states(path, loop, finite_endpoint=None, history=(), monitors=(), *, capture=False):
    """Read the full lasso, since EBMC JSON stops at the first bad frame."""
    scopes = []
    codes = {}
    values = {}
    states = []
    time = None
    updates = set()
    lines = path.read_text().splitlines()
    markers = [s.strip() for s in lines
               if s.lstrip().startswith(("$comment witness loop", "$comment finite witness"))]
    check(len(markers) == 1, "missing or duplicate VCD witness marker")
    if loop is None:
        check(markers[0] == "$comment finite witness with proved total extension $end",
              "missing JSON loop start")
        if finite_endpoint is None:
            return []
        end = finite_endpoint
    else:
        marker = re.fullmatch(r"\$comment witness loop (\d+) -> (\d+) \(equal endpoints\) \$end", markers[0])
        check(marker and int(marker[1]) == loop, "JSON and VCD loop start differ")
        end = int(marker[2])
    for line in lines:
        if capture:
            check(CAPTURE not in line, "unexpected capture VCD record")
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "$scope":
            scopes.append(fields[2])
        elif fields[0] == "$upscope":
            scopes.pop()
        elif fields[0] == "$var":
            _, _, width, code, name, *_ = fields
            check(not code.startswith("ebmc::"), "reserved history VCD code")
            prefix = scopes[1:] if scopes and scopes[0] == "$root" else scopes
            check(code not in codes, f"duplicate VCD code {code}")
            signal = "Verilog::$root." + ".".join([*prefix, name])
            if MONITOR in signal or MONITOR in code:
                check(signal in monitors, f"unexpected monitor declaration {signal}")
            codes[code] = signal, int(width)
        elif fields[0].startswith("#"):
            updates.clear()
            if time is not None:
                states.append(list(values.values()))
            time = int(fields[0][1:])
            check(time == len(states), "missing VCD witness frame")
        elif time is not None:
            if line[0] == "b":
                bits, code = fields
                binary = bits[1:].lower()
                value = f"{len(binary)}'b{binary}"
            else:
                value, code = line[0], line[1:]
            if MONITOR in code:
                check(code in codes and MONITOR in codes[code][0], "unbound monitor VCD code")
            if code.startswith("ebmc::"):
                # Instrumented traces emit updates without $var declarations.
                check(code in history and code not in updates, f"invalid history VCD code {code}")
                updates.add(code)
                width = len(binary) if line[0] == "b" else 1
                values[code] = {"identifier": code, "value": value, "vcd_width": width}
            elif code in codes:
                name, width = codes[code]
                if capture or MONITOR in name:
                    check(name not in updates, f"duplicate monitor update {name}")
                    updates.add(name)
                values[code] = {"identifier": name, "value": value, "vcd_width": width}
            elif capture:
                raise ValueError("unknown capture VCD code")
    if time is not None:
        states.append(list(values.values()))
    check(end == len(states) - 1, "wrong VCD witness length")
    return states


def compare_aiger(native, slang, run, out, abc, aigtoaig):
    native.equivalent_interface(slang)
    pairs = ["cec"] if not native.states else ["dsec", "cec"]
    for engine in pairs:
        files = []
        for mode, model in ((NATIVE, native), (SLANG, slang)):
            ascii_file = out / f"{mode}.{engine}.aag"
            binary_file = ascii_file.with_suffix(".aig")
            model.save_for_abc(ascii_file, opened=engine == "cec")
            run([aigtoaig, ascii_file, binary_file], f"{mode}.{engine}.convert")
            files.append(binary_file.name)
        proof = run([abc, "-c", f"{engine} {files[0]} {files[1]}"], engine, cwd=out)
        check(re.search(
            r"(?im)^(?:Networks are (?:sequentially )?equivalent|Networks are equivalent)",
            proof.stdout,
        ), f"ABC {engine} did not report equivalence")


def btor_miter(left, right, destination):
    """Compare named BTOR2 observations with shared inputs and current state."""
    nodes = []
    shared = {}

    def emit(*tokens):
        nodes.append(" ".join(map(str, (len(nodes) + 1, *tokens))))
        return len(nodes)

    def translate(path):
        refs = {}
        named = {}
        observations = {}
        constraints = []

        def ref(text):
            old = int(text)
            return refs[abs(old)] * (1 if old > 0 else -1)

        for line in path.read_text().splitlines():
            fields = line.partition(";")[0].split()
            if not fields:
                continue
            number, kind, *args = fields
            if kind == "sort":
                sort = (kind, *args) if args[0] == "bitvec" else (
                    kind, "array", ref(args[1]), ref(args[2])
                )
                if sort not in shared:
                    shared[sort] = emit(*sort)
                node = shared[sort]
            elif kind in ("state", "input"):
                check(len(args) == 2, f"unnamed BTOR2 {kind}")
                name = args[1]
                key = (kind, ref(args[0]), name)
                check(name not in named, f"duplicate BTOR2 symbol {name}")
                if key not in shared:
                    shared[key] = emit("input", key[1], f"shared_{len(shared)}")
                node = shared[key]
                named[name] = key
            elif kind == "constraint":
                constraints.append(ref(args[0]))
                continue
            elif kind in ("init", "next", "bad", "output"):
                if kind in ("init", "next"):
                    target = ref(args[1])
                    key, term, sort = (kind, target), ref(args[2]), ref(args[0])
                else:
                    check(len(args) == 2, f"unnamed BTOR2 {kind}")
                    key, term, sort = (kind, args[1]), ref(args[0]), None
                check(key not in observations, f"duplicate BTOR2 observation {key}")
                observations[key] = (term, sort)
                continue
            else:
                raw = {
                    "const": 1, "constd": 1, "consth": 1,
                    "slice": 2, "uext": 1, "sext": 1,
                }.get(kind, 0)
                vals = [ref(token) for token in (args[:-raw] if raw else args)]
                node = emit(kind, *vals, *(args[-raw:] if raw else []))
            refs[int(number)] = node
        return named, observations, constraints

    bool_sort = emit("sort", "bitvec", 1)
    shared["sort", "bitvec", "1"] = bool_sort
    native, native_obs, native_constraints = translate(left)
    slang, slang_obs, slang_constraints = translate(right)
    check(native == slang, "BTOR2 input or state interface differs")
    check(native_obs and native_obs.keys() == slang_obs.keys(),
          "empty or differing BTOR2 observation sets")

    def conjunction(terms):
        result = emit("one", bool_sort)
        for term in terms:
            result = emit("and", bool_sort, result, term)
        return result

    native_obs["constraint", 0] = conjunction(native_constraints), None
    slang_obs["constraint", 0] = conjunction(slang_constraints), None
    for key, (left_term, left_sort) in native_obs.items():
        right_term, right_sort = slang_obs[key]
        check(left_sort == right_sort, f"BTOR2 sort mismatch: {key}")
        different = emit("neq", bool_sort, left_term, right_term)
        emit("bad", different)
    destination.write_text("\n".join(nodes) + "\n")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def command_runner(ebmc, out, root):
    elf_sha = digest(ebmc)

    def run(cmd, tag, ok=(0,), cwd=root):
        cmd = list(map(str, cmd))
        check(digest(ebmc) == elf_sha, "EBMC ELF changed during the gate")
        with (out / "commands.log").open("a") as stream:
            stream.write(f"{elf_sha} {shlex.join(cmd)}\n")
        result = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, timeout=120)
        (out / f"{tag}.stdout").write_text(result.stdout)
        (out / f"{tag}.stderr").write_text(result.stderr)
        check(result.returncode in ok,
              f"{tag} exited {result.returncode}: {result.stderr.strip()}")
        return result

    return run


def check_report(result, props, backend=None):
    lines = result_lines(result.stdout)
    check(len(lines) == len(props) and all(
        any(line.startswith("[" + n.removeprefix("Verilog::$root.") + "] ") and
            line.endswith(": " + p["status"]) for line in lines) for n, p in props.items()),
        "printed verdicts and report disagree")
    if backend:
        failed = any(p["status"] not in ("PROVED", "PROVED up to bound 20", "ASSUMED")
                     for p in props.values())
        check(result.returncode == (10 if failed else 0), "monitor exit code differs from report")
        if backend == "bmc":
            check(all(1 <= len(p.get("trace", {}).get("states", [])) <= 21
                      for p in props.values() if p["status"] == "REFUTED"),
                  "missing or out-of-bound monitor witness")
    return lines


def monitor_roles(symbols, top, properties):
    typed = re.findall(r"(?m)^      \d+: verilog_(assert|assume|restrict)_property\n"
                       r"          \* identifier: (\S+)$", symbols["Verilog::" + top][1])
    check(sorted(n for _, n in typed) == sorted(properties), "expected flat concurrent properties")
    return ([n for k, n in typed if k == "assert"], [n for k, n in typed if k != "assert"])


def assertion_locals(symbols):
    declarations = {name for name, (typ, _, _) in symbols.items()
                    if typ.splitlines()[0].strip() in ("type:  verilog_sva_named_property",
                                                       "type:  verilog_sva_named_sequence")}
    lanes = set()
    for name, (typ, _, _) in symbols.items():
        if name.rpartition(".")[0] not in declarations:
            continue
        kind = typ.splitlines()[0].strip()
        if kind == "type:  bool":
            width = 1
        else:
            widths = re.findall(r"(?m)^      \* width: (\d+)$", typ)
            check(kind in ("type:  unsignedbv", "type:  signedbv") and len(widths) == 1
                  and widths[0] in ("1", "2", "3", "4"), "unsupported assertion local type")
            width = int(widths[0])
        # --show-varmap omits the subscript for a one-bit word.
        lanes.update(name if width == 1 else f"{name}[{i}]" for i in range(width))
    return lanes


def raw_rejection(result, fmt, assertions, assumptions):
    matches = re.findall(rf"(?m){fmt}: unsupported (property|assumption) '([^']+)' "
                         r"\(expected always with a non-temporal operand\)$", result.stderr)
    check(result.returncode == 6 and len(matches) == 1, f"unexpected {fmt} failure")
    kind, name = matches[0]
    check("Verilog::$root." + name in (assertions if kind == "property" else assumptions),
          f"unexpected rejected {kind} {name}")
    return kind, name


def row_gate(row, options, root, counts=None):
    out = options.out / row["case"]
    out.mkdir(exist_ok=True)
    run = command_runner(options.ebmc, out, root)
    capture = row["mode"] == "capture"
    monitor = capture or row["mode"] == "monitor"
    if capture:
        check("--initial-zero" not in shlex.split(row["args"]), "capture reset override")
    if monitor:
        check((row.get("origin_commit") or row.get("control_source")) and row["staged_sha256"]
              and not row["pedantic_diagnostic"] and not row.get("probes")
              and all(re.fullmatch(r"-D\w+(?:=\d+)?|--initial-zero", a)
                      for a in shlex.split(row["args"])), "invalid monitor options")
    if row.get("origin_commit") or row.get("control_source"):
        sources = options.out / "inputs"
        sources.mkdir(exist_ok=True)
        staged = sources / Path(row["sources"]).name
        if row.get("control_source"):
            staged.write_text(row["control_source"])
        else:
            source = subprocess.run(
                ["git", "show", f"{row['origin_commit']}:{row['origin_path']}"],
                cwd=root, capture_output=True, check=True,
            )
            staged.write_bytes(source.stdout)
            if row.get("source_diff"):
                patched = subprocess.run(
                    ["patch", "--batch", "--forward", "--fuzz=0", staged],
                    text=True, input=row["source_diff"], capture_output=True,
                )
                check(patched.returncode == 0, f"could not stage {staged.name}: {patched.stdout}")
        check(digest(staged) == row["staged_sha256"], f"staging hash mismatch: {staged.name}")
        row = {**row, "sources": shlex.quote(str(staged))}

    design = [row["top"]] if row["top"] else []
    design = ["--top", *design] if design else design
    for path in shlex.split(row["sources"]):
        if path.startswith("crisp:"):
            design.append(options.crisp / path.removeprefix("crisp:"))
        else:
            design.append(root / path)
    design += shlex.split(row["args"])

    def ebmc(mode, stage, *flags, ok=(0,)):
        result = run([options.ebmc, "--frontend", mode, *design, *flags],
                     f"{mode}.{stage}", ok=ok)
        if monitor:
            check("using --frontend ebmc" not in result.stdout + result.stderr, "monitor fallback")
        return result

    def verdicts(mode, stage, *args, empty=False):
        report = out / f"{mode}.{stage}.json"
        result = ebmc(mode, stage, *args, "--json-result", report,
                      "--vcd", out / f"{mode}.{stage}", ok=(0, 6, 10) if empty else (0, 10))
        if report.exists():
            values = json.loads(report.read_text())["properties"]
        else:
            check(empty and "no properties" in (result.stdout + result.stderr).lower(),
                  "missing property verdict report")
            values = []
        check(len(values) == len({value["identifier"] for value in values}),
              "duplicate property identifier in verdicts")
        return result, {value["identifier"]: value for value in values}

    if row["mode"] == "class-b":
        # E97. Only this input may differ. Once native agrees, run the
        # complete strict gate below before counting the row as equal.
        check(row["origin_commit"] and not row["control_source"] and not row["source_diff"]
              and row["origin_path"] == "regression/slang/m1-generate/mixed.sv"
              and row["case"] == "m1-mixed-generate" and row["top"] == "main"
              and not row["args"] and not row["shape_sha256"]
              and row["staged_sha256"] ==
              "c852cca9c3c65abd962d29707677d098837f187f3f1fa975edd911f46e1325a5",
              "unrecognized class (b) control")
        proved = (0, ["[main.p] always main.y: PROVED up to bound 2"])
        refuted = (10, ["[main.p] always main.y: REFUTED"])
        observations = {}
        for mode in (NATIVE, SLANG, "slang"):
            result = ebmc(mode, "mixed-case", "--bound", "2", ok=(0, 10))
            check("using --frontend ebmc" not in result.stderr + result.stdout,
                  "unexpected fallback on the mixed generate case")
            observations[mode] = result.returncode, result_lines(result.stdout)
        check(observations[NATIVE] in (refuted, proved)
              and observations[SLANG] == observations["slang"] == proved,
              f"verdict diff: unexpected mixed generate case results {observations}")
        if observations[NATIVE] == refuted:
            print("E97 class (b): native REFUTED, both slang routes PROVED up to bound 2")
            return "class-b", False, 0

    if row["mode"] == "fallback":
        if row["case"] == "m1-e98-automatic-local":
            check(row["control_source"] and row["staged_sha256"] ==
                  "41eeeacc6e29f35deeb3d8f9445d7af86bb17e4a4ca3203e71591b7543944f8a",
                  "unexpected automatic-local input")
            strict = ebmc(SLANG, "strict-gap", "--bound", "20", ok=(2,))
            check("slang frontend: automatic local variable not supported" in strict.stderr
                  and "using --frontend ebmc" not in strict.stderr + strict.stdout,
                  "expected strict rejection of the automatic local")
        native, n_props = verdicts(NATIVE, "bmc", "--bound", "20")
        relaxed, s_props = verdicts("slang", "bmc", "--bound", "20")
        if row["case"] == "m1-e98-automatic-local":
            check("slang frontend: automatic local variable at " in relaxed.stderr,
                  "wrong fallback reason for the automatic local")
            check_automatic_local(out, NATIVE, native, n_props)
            check_automatic_local(out, "slang", relaxed, s_props)
        warning = "not supported; using --frontend ebmc for this design"
        check(relaxed.stderr.count(warning) == 1 and warning not in relaxed.stdout,
              "expected exactly one fallback warning on stderr")
        check(native.returncode == relaxed.returncode and n_props == s_props
              and result_lines(native.stdout) == result_lines(relaxed.stdout), "fallback parity failure")
        print("Identical-export input pairings: 0")
        return "fallback", False, 0

    frontend = SLANG
    native_dump = ebmc(NATIVE, "symbols", "--show-symbol-table")
    slang_dump = ebmc(SLANG, "symbols", "--show-symbol-table", ok=(0, 2))
    approved = row["pedantic_diagnostic"]
    check(not approved or slang_dump.returncode == 2, "expected strict diagnostic")
    if slang_dump.returncode != 0:
        diagnostics = slang_dump.stderr
        check(approved and approved in diagnostics, "strict elaboration failure")
        frontend = "slang"
        slang_dump = ebmc(frontend, "symbols-permissive", "--show-symbol-table")
        if approved == "-Wunconnected-input-port":
            ports = re.findall(r"warning: input port '([^']+)' has no connection",
                               slang_dump.stderr)
            check(sorted(ports) == ["clk", "d"], "expected one warning per input")
            for mode in (NATIVE, frontend):
                report = ebmc(mode, "undriven", "--undriven-report")
                check("UNDRIVEN\tmain.u.d\t" in report.stdout, "missing free data input")
    for dump in (native_dump, slang_dump):
        check("using --frontend ebmc for this design" not in dump.stderr + dump.stdout,
              "unexpected whole-design fallback")
    native_hierarchy = ebmc(NATIVE, "hierarchy", "--show-module-hierarchy").stdout
    native_tree = model_output(native_hierarchy)
    slang_tree = model_output(ebmc(frontend, "hierarchy", "--show-module-hierarchy").stdout)
    check(native_tree == slang_tree, f"module hierarchy differs:\n{diff(native_tree, slang_tree)}")
    properties, value_differences = typed_differences(
        read_symbols(without_locations(native_dump.stdout)),
        read_symbols(without_locations(slang_dump.stdout)),
        native_hierarchy,
    )
    for switch in ("--show-rtl", "--show-properties"):
        native = model_output(ebmc(NATIVE, switch[2:], switch).stdout)
        slang = model_output(ebmc(frontend, switch[2:], switch).stdout)
        check(native == slang, f"{switch} differs:\n" + diff(native, slang))

    shape_diff = "\n".join(value_differences)
    (out / "shapes.diff").write_text(shape_diff)
    fingerprint = hashlib.sha256(shape_diff.encode()).hexdigest()
    pin = row.get("shape_sha256")
    classes = set(filter(None, row.get("shape_classes", "").split(";")))
    subforms = set(filter(None, row.get("shape_subforms", "").split(";")))

    aiger = {}
    identical_pairings = 0
    inputs = {}
    exported = {}
    raw_maps, failures = {}, []
    if monitor:
        check(not shape_diff, "monitor requires exact module values")
        symbols = read_symbols(without_locations(native_dump.stdout))
        roles = monitor_roles(symbols, row["top"], properties)
    for mode in (NATIVE, frontend):
        model = out / f"{mode}.aag"
        result = ebmc(mode, "aiger", "--aiger", "--outfile", model, ok=(0, 2, 6, 10))
        if monitor:
            failures.append(raw_rejection(result, "AIGER", *roles))
            btor = ebmc(mode, "btor2", "--btor2", "--outfile", out / f"{mode}.btor2", ok=(6,))
            failures.append(raw_rejection(btor, "BTOR2", *roles))
            raw_maps[mode] = ebmc(mode, "raw-map", "--show-varmap").stdout
            model = out / f"{mode}.monitor.aag"
            ebmc(mode, "monitor", *FUNCTIONAL, "--aiger", "--outfile", model)
            inputs[mode] = model, ebmc(mode, "monitor-map", *FUNCTIONAL, "--show-varmap").stdout
            continue
        if result.returncode == 0:
            varmap = ebmc(mode, "varmap", "--show-varmap").stdout
            inputs[mode] = model, varmap
        else:
            check("AIGER: unsupported" in result.stdout + result.stderr,
                  "unexpected AIGER export failure")
        exported[mode] = result.returncode
    if len(inputs) == 2:
        identical = inputs[NATIVE][0].read_bytes() == inputs[frontend][0].read_bytes()
        for mode, (model, varmap) in inputs.items():
            aiger[mode] = Aag(
                model, varmap, row.get("probes", "").split(","), row["top"],
                identical_export=identical and not monitor,
            )
            if monitor:
                check(len(set(failures)) == 1, "raw exporter rejections differ")
                owner = "Verilog::$root." + failures[0][1] if capture else None
                aiger[mode].bind_monitors(model.read_text(), raw_maps[mode], *roles,
                                          capture_owner=owner,
                                          local_names=assertion_locals(symbols) if capture else ())
        compare_aiger(aiger[NATIVE], aiger[frontend], run, out, options.abc, options.aigtoaig)
        identical_pairings = aiger[NATIVE].identical_pairings
    else:
        print(f"AIGER export unavailable: {exported}; checking BTOR2 miter at depth 20")
        models = []
        for mode in (NATIVE, frontend):
            model = out / f"{mode}.btor2"
            ebmc(mode, "btor2", "--btor2", "--outfile", model)
            models.append(model)
        product = out / "miter.btor2"
        btor_miter(*models, product)
        report = out / "btor-miter.json"
        run([options.ebmc, product, "--bound", "20", "--json-result", report],
            "btor-miter")
        results = json.loads(report.read_text())["properties"]
        check(results and all(p["status"] == "PROVED up to bound 20" for p in results),
              "BTOR2 miter did not prove every observation through depth 20")

    print(f"Identical-export input pairings: {identical_pairings}")
    engines = [("bmc", ["--bound", "20"]), ("kind", ["--k-induction", "--bound", "20"])]
    if len(aiger) == 2:
        engines.append(("pdr", ["--new-ic3"]))
    if monitor:
        engines.append(("functional", FUNCTIONAL))
    unsupported = replays = 0
    definitive, bounded = {}, set()
    for backend, flags in engines:
        verdict = []
        witnesses = {}
        for mode in (NATIVE, frontend):
            result, props = verdicts(mode, backend, *flags, empty=not properties)
            if approved == "-Wunconnected-input-port" and backend == "bmc":
                check("main.u.p: finite bad frame 0 " in result.stdout
                      and "[main.u.p] always !main.u.d: REFUTED" in result.stdout,
                      "expected frame-zero refutation on the floating input")
            check(sorted(props) == sorted(properties), f"{backend} property set changed")
            if monitor:
                check_report(result, props, backend)
            verdict.append((
                result.returncode, {p: r["status"] for p, r in props.items()},
                result_lines(result.stdout),
            ))
            witnesses[mode] = props, result.stdout
        check(verdict[0] == verdict[1], f"verdict diff: {backend}: {verdict}")
        for mode, (props, stdout) in witnesses.items():
            for identifier, details in props.items():
                status = details["status"]
                if capture and identifier in roles[0]:
                    if identifier != owner:
                        check(status == ("PROVED up to bound 20" if backend == "bmc" else "PROVED"),
                              "verdict diff: capture invariant did not prove")
                    elif backend in RAW_LIMITS:
                        check(status == RAW_LIMITS[backend], "unexpected raw capture result")
                if monitor:
                    if backend in RAW_LIMITS and status == RAW_LIMITS[backend]:
                        check(identifier in roles[0], "unsupported monitor assumption")
                        unsupported += int(mode == NATIVE)
                    elif identifier in roles[1]:
                        check(status == "ASSUMED", "dropped monitor constraint")
                    else:
                        check(status in ("PROVED", "REFUTED") or
                              (backend == "bmc" and status == "PROVED up to bound 20"),
                              f"invalid {backend} monitor result {status}")
                        if status in ("PROVED", "REFUTED"):
                            check(definitive.setdefault(identifier, status) == status,
                                  f"verdict diff: incompatible engines for {identifier}")
                        if status == "PROVED up to bound 20":
                            bounded.add(identifier)
                        if status == "REFUTED" and identifier in bounded:
                            check(len(details.get("trace", {}).get("states", [])) > 21,
                                  f"verdict diff: refuted within BMC bound for {identifier}")
                    if status != "REFUTED":
                        stem = f"{mode}.{backend}." + identifier.removeprefix("Verilog::$root.")
                        check("trace" not in details and not (out / (stem + "_counterexample.vcd")).exists(),
                              "stale monitor evidence")
                if details["status"].startswith("REFUTED"):
                    check(mode in aiger, "BTOR2 witness replay not available")
                    name = identifier.removeprefix("Verilog::$root.")
                    vcd = out / f"{mode}.{backend}.{name}_counterexample.vcd"
                    aiger[mode].replay(identifier, details.get("trace", {}), vcd,
                                       word_bmc=backend == "bmc", stdout=stdout)
                    replays += 1
    if shape_diff:
        check(pin == fingerprint and classes and classes <= SHAPE_CLASSES
              and row.get("shape_reason")
              and row.get("shape_reviewer") == "crisp-engineer-sol6-high"
              and ("declaration grouping" not in classes
                   or (subforms and subforms <= DECLARATION_FORMS)),
              f"unreviewed module shape fingerprint {fingerprint}")
        check(len(aiger) == 2, "a pinned module shape requires ABC equivalence")
    else:
        check(not pin, "stale module shape allowance")
    if counts is not None:
        counts.update(cec=int(bool(aiger)), dsec=int(bool(aiger and aiger[NATIVE].states)),
                      replays=replays, monitor_rows=int(monitor and not capture), raw_unsupported=unsupported)
        if capture:
            counts.update(capture_rows=1, capture_raw_unsupported=unsupported)
    return ("strict" if frontend == SLANG else "pedantic", bool(shape_diff), identical_pairings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ebmc", type=Path, required=True)
    parser.add_argument("--ebmc-repo", type=Path, required=True)
    parser.add_argument("--crisp", type=Path, default=HERE.parents[1])
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--abc", default="yosys-abc")
    parser.add_argument("--aigtoaig", default="aigtoaig")
    parser.add_argument("--manifest", type=Path, default=HERE / "corpus.tsv")
    options = parser.parse_args()
    options.ebmc = options.ebmc.resolve()
    options.crisp = options.crisp.resolve()
    options.out = options.out.resolve()
    options.out.mkdir(parents=True, exist_ok=False)
    lines = [line for line in options.manifest.read_text().splitlines(keepends=True)
             if line.strip() and not line.startswith("#")]
    rows = csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE)
    escape = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\"}
    results = {}
    pinned = 0
    paired = 0
    counts = Counter()
    for row in rows:
        for field in ("control_source", "source_diff"):
            row[field] = re.sub(r"\\([nrt\\])", lambda m: escape[m[1]], row.get(field) or "")
        print(row["case"], flush=True)
        try:
            status, allowlisted, pairings = row_gate(row, options, options.ebmc_repo.resolve(), counts)
            pinned += allowlisted
            paired += pairings
        except (ValueError, OSError, subprocess.TimeoutExpired) as error:
            status = "failed"
            print(f"{row['case']}: {error}", flush=True)
            if "verdict diff:" in str(error):
                print("Stopping on a verdict difference.", flush=True)
                return 1
        results[status] = results.get(status, 0) + 1
    print("status\tcount")
    if counts["monitor_rows"] or counts["capture_rows"]:
        counts["total"] = sum(results.values())
        results.update(counts)
    for status, count in sorted({**results, "allowlisted_rows": pinned,
                                 "identical_export_input_pairings": paired}.items()):
        print(f"{status}\t{count}")
    return 1 if not results or "failed" in results else 0


if __name__ == "__main__":
    raise SystemExit(main())
