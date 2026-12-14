"""Mutation checks for driver and fixed-array witnesses and hidden AIGER choices."""
import unittest
from unittest.mock import Mock

from differential import Aag, assertion_locals, check_report


# An anonymous write chooses 00 or 11 for the first word. Address 1
# constrains the write to 00. The bad state reads 11 at address 1.
CIRCUIT = """aag 9 2 4 0 3 1 1
2
4
6 4 1
8 4
10 10
12 12 1
18
15
14 2 4
16 6 8
18 2 16
i0 addr[0]
l0 words[0]
l1 words[1]
l2 words[2]
l3 words[3]
b0 bad
"""


def model(identical=True):
    file = Mock()
    file.read_text.return_value = CIRCUIT
    return Aag(file, "", [], "main", identical_export=identical)


def frame(addr, words):
    return [{"identifier": "addr", "value": addr},
            {"identifier": "words", "lhs_type": "unpacked array [2] of [1:0]", "value": words}]


class ReplayTest(unittest.TestCase):
    def setUp(self):
        self.frames = [frame("0", "{ 2'b01, 2'b10 }"), frame("1", "{ 2'b11, 2'b10 }")]

    def replay(self):
        model().replay("bad", {"states": self.frames}, None)

    def test_exact(self):
        self.replay()

    def test_pairing(self):
        with self.assertRaisesRegex(ValueError, "unnamed"):
            model(False)

    def test_required_input(self):
        for change in ({}, {"value": ""}, {"value": "2'b00"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.frames[0][0] = {"identifier": "addr", **change}
                self.replay()

    def test_address_width(self):
        self.frames[1][0]["value"] = "3"
        with self.assertRaisesRegex(ValueError, "out-of-width"):
            self.replay()

    def test_address(self):
        self.frames[1][0]["value"] = "0"
        with self.assertRaisesRegex(ValueError, "does not refute"):
            self.replay()

    def test_constraint_and_successor(self):
        self.frames[0][0]["value"] = "1"
        with self.assertRaisesRegex(ValueError, "transition"):
            self.replay()

    def test_word_order(self):
        self.frames[0][1]["value"] = "{ 2'b10, 2'b01 }"
        with self.assertRaisesRegex(ValueError, "reset"):
            self.replay()

    def test_required_word(self):
        for words in ("{ 2'b01 }", "{ 2'b01, 1'b1 }", "{ 2'b01, 2'b1x }"):
            with self.subTest(words=words), self.assertRaisesRegex(ValueError, "array word"):
                self.frames[0][1]["value"] = words
                self.replay()

    def test_missing_array(self):
        self.frames[1].pop()
        with self.assertRaisesRegex(ValueError, "missing witness signal"):
            self.replay()

    def test_limit(self):
        circuit = model()
        circuit.anonymous = list(range(2, 20, 2))
        with self.assertRaisesRegex(ValueError, "too many anonymous"):
            circuit.replay("bad", {"states": self.frames}, None)

    def test_torn_collision(self):
        self.frames[1][1]["value"] = "{ 2'b01, 2'b10 }"
        with self.assertRaisesRegex(ValueError, "transition"):
            self.replay()


# q is a generated input. Its hidden charge latch samples q, and
# the constraint requires q to hold when released. copy = {1, q}.
DRIVER = """aag 4 1 1 0 2 2 2
2
4 2 4
2
3
7
9
6 2 5
8 4 3
i0 convert::input0[0]
b0 high
b1 low
"""
MAP = """  convert::input0=0->false (input)
  Verilog::$root.main.q=0->false (wire)
  Verilog::$root.main.q::charge=1->0 (latch)
  Verilog::$root.main.copy[0]=0->false (wire)
  Verilog::$root.main.copy[1]=true->false (wire)
"""
VCD = """$comment witness loop 0 -> 2 (equal endpoints) $end
$scope module main $end
$var wire 1 a q $end
$var wire 2 b copy $end
$upscope $end
#0
1a
b11 b
#1
#2
"""


class DriverReplayTest(unittest.TestCase):
    def replay(self, circuit=DRIVER, mapping=MAP, vcd=VCD, q="1", copy="2'b11", prop="high", loop=True):
        file, wave = Mock(), Mock()
        file.read_text.return_value = circuit
        wave.read_text.return_value = vcd
        model = Aag(file, mapping, [], "main")
        self.assertEqual(model.inputs, {"convert::input0[0]": 2})
        self.assertEqual(model.anonymous, [])
        state = [{"identifier": "Verilog::$root.main.q", "value": q},
                 {"identifier": "Verilog::$root.main.copy", "value": copy}]
        trace = {"states": [state]}
        if loop:
            trace["loop_start"] = 0
        model.replay(prop, trace, wave)

    def test_charge_reset(self):
        self.replay()
        self.replay(q="0", copy="2'b10", prop="low", vcd=VCD.replace("1a\nb11", "0a\nb10"))
        with self.assertRaises(ValueError):
            self.replay(circuit=DRIVER.replace("4 2 4", "4 2 0"))

    def test_exact_map(self):
        for old, new in (("input0=0", "input0=1"), ("q=0", "q=!0"),
                         ("charge=1->0", "charge=1->1"), ("q::charge", "prior")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.replay(mapping=MAP.replace(old, new))

    def test_sparse_alias(self):
        for mapping in (MAP.replace("=true", "=!0"), MAP.replace("copy[1]", "copy[2]")):
            with self.assertRaisesRegex(ValueError, "inverted|incomplete"):
                self.replay(mapping=mapping)

    def test_loop_metadata(self):
        marker, rest = VCD.split("\n", 1)
        for vcd in (rest, marker + "\n" + VCD, VCD.replace("loop 0", "loop 1")):
            with self.assertRaisesRegex(ValueError, "VCD"):
                self.replay(vcd=vcd)
        with self.assertRaisesRegex(ValueError, "JSON"):
            self.replay(loop=False)

    def test_required_samples(self):
        for value in ("", "1'b1", "2'b1z", "2'b01"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.replay(copy=value)
        with self.assertRaisesRegex(ValueError, "aliases"):
            self.replay(copy="2'b10", vcd=VCD.replace("b11", "b10"))

    def test_prefix_and_suffix(self):
        with self.assertRaisesRegex(ValueError, "prefix"):
            self.replay(q="0", copy="2'b10")
        for change in ("xa", "b1z b", "0a\nb10 b"):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.replay(vcd=VCD.replace("#1", "#1\n" + change))
        with self.assertRaisesRegex(ValueError, "VCD width"):
            self.replay(vcd=VCD.replace("wire 2", "wire 3"))

    def test_endpoint_and_closure(self):
        # Remove the hold constraint. A later bad output cannot replace
        # the JSON endpoint, and the last charge must still equal reset.
        driven = DRIVER.replace("7\n9\n", "1\n1\n")
        self.replay(circuit=driven)
        pulse = VCD.replace("#1", "#1\n0a\nb10 b")
        with self.assertRaisesRegex(ValueError, "does not refute"):
            self.replay(circuit=driven, vcd=pulse, prop="low")
        with self.assertRaises(ValueError):
            self.replay(circuit=driven.replace("4 2 4", "4 2 1"), vcd=pulse)


# main.x[3:2] is undriven. The AIGER state stores both physical bits.
# The high bit is also visible through a separate output.
HELD = """aag 2 0 2 1 0 1
2 2 2
4 4 4
4
4
o0 Verilog::$root.main.y[0]
b0 bad
"""
RANGE = """  Verilog::$root.main.x[0]=true->false (wire)
  Verilog::$root.main.x[1]=false->false (wire)
  Verilog::$root.main.x[2]=0->false (wire)
  Verilog::$root.main.x[3]=1->false (wire)
  Verilog::$root.main.x::undriven_2[0]=0->0 (latch)
  Verilog::$root.main.x::undriven_2[1]=1->1 (latch)
  Verilog::$root.main.y=1->false (output)
"""


class UndrivenReplayTest(unittest.TestCase):
    def replay(self, mapping=RANGE, circuit=HELD, words=("4'b1001", "4'b1001"), y="1", width=4):
        file, wave = Mock(), Mock()
        file.read_text.return_value = circuit
        model = Aag(file, mapping, [], "main")
        labels = dict(model.states)
        states = [[{"identifier": "Verilog::$root.main.x", "value": word},
                   {"identifier": "Verilog::$root.main.y", "value": y}] for word in words]
        ywidth, sample = (2, f"b{y[3:]} b") if y.startswith("2'b") else (1, y + "b")
        wave.read_text.return_value = f"""$comment finite witness with proved total extension $end
$scope module main $end
$var wire {width} a x $end
$var wire {ywidth} b y $end
$upscope $end
""" + "".join(f"#{i}\nb{word[3:]} a\n{sample}\n" for i, word in enumerate(words))
        model.replay("bad", {"states": states}, wave)
        self.assertEqual(labels, model.states)
        self.assertFalse(model.anonymous)

    def test_nonzero_offset(self):
        self.replay()

    def test_scalar_siblings(self):
        mapping = """  Verilog::$root.main.x=0->false (wire)
  Verilog::$root.main.x::undriven_0=0->0 (latch)
  Verilog::$root.main.y=1->false (wire)
  Verilog::$root.main.y::undriven_0=1->1 (latch)
"""
        siblings = "aag 2 0 2 0 0 1\n2 2 2\n4 4 4\n4\nb0 bad\n"
        self.replay(mapping=mapping, circuit=siblings, words=("1'b0",), width=1)
        swapped = mapping.replace("0->0", "1->1", 1).replace("y::undriven_0=1->1", "y::undriven_0=0->0")
        with self.assertRaisesRegex(ValueError, "unmatched"):
            self.replay(mapping=swapped, circuit=siblings, words=("1'b0",), width=1)
        with self.assertRaisesRegex(ValueError, "empty witness"):
            self.replay(mapping=mapping, circuit=siblings, words=("",), width=1)

    def test_output_identity(self):
        for mapping in (RANGE.split("  Verilog::$root.main.y")[0], RANGE.replace("y=1", "y=0")):
            with self.assertRaisesRegex(ValueError, "output mismatch"):
                self.replay(mapping=mapping, y="0")
        for circuit in (HELD.replace("4\n4\no0", "2\n4\no0"), HELD.replace("y[0]", "z[0]")):
            with self.assertRaisesRegex(ValueError, "output mismatch"):
                self.replay(circuit=circuit)

    def test_output_high_bit(self):
        mapping = RANGE.replace("y=1", "y[0]=1") + "  Verilog::$root.main.y[1]=true->false (output)\n"
        circuit = HELD.replace("2 1 0 1", "2 2 0 1").replace("4\n4\no0", "4\n1\n4\no0")
        circuit = circuit.replace("b0 bad", "o1 Verilog::$root.main.y[1]\nb0 bad")
        self.replay(mapping, circuit, y="2'b11")
        with self.assertRaisesRegex(ValueError, "constant bit"):
            self.replay(mapping, circuit, y="2'b01")

    def test_free_self_loop(self):
        for row in ("2 0 2", "2 2 0", "2 2", "2 2 1"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.replay(circuit=HELD.replace("2 2 2", row))

    def test_exact_range(self):
        for old, new in (("2[0]=0->0", "2[0]=0->1"), ("x[2]=0", "sibling[2]=0"),
                         ("undriven_2[1]", "undriven_4[0]"),
                         ("undriven_2[0]", "undriven_1[1]"), ("undriven_2[0]", "undriven_2"),
                         ("x[3]=1", "x[3]=!1"), ("x[2]=0", "x[2]=1"),
                         ("::undriven_2", "::other_2")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.replay(mapping=RANGE.replace(old, new))
        with self.assertRaises(ValueError):
            self.replay(mapping=RANGE + "  Verilog::$root.main.x::undriven_3=1->1 (latch)\n")
        for k in ("x[2]=", "undriven_2[0]", "undriven_2[1]"):
            with self.subTest(k=k), self.assertRaises(ValueError):
                self.replay(mapping="".join(line for line in RANGE.splitlines(True) if k not in line))

    def test_consumed_samples(self):
        for word in ("", "3'b001", "4'b1x01", "4'b1101", "4'b1000"):
            with self.subTest(word=word), self.assertRaises(ValueError):
                self.replay(words=(word, "4'b1001"))
        with self.assertRaisesRegex(ValueError, "aliases"):
            self.replay(y="0")


# The bad output is !d delayed twice. The first transition is inverted.
PAST = """aag 3 1 2 0 0 1
2
4 3
6 4
6
i0 Verilog::$root.main.d[0]
b0 bad
"""
PAST_MAP = """  Verilog::$root.main.d=0->false (input)
  ebmc::$past1@1=1->!0 (latch)
  ebmc::$past2@2=2->1 (latch)
"""


class HistoryReplayTest(unittest.TestCase):
    def replay(self, mapping=PAST_MAP, circuit=PAST, *, word=False, samples=True,
               previous="011", omit="", suffix="", loop=2, extend=False):
        file, wave = Mock(), Mock()
        file.read_text.return_value = circuit
        states = []
        vcd = [f"$comment witness loop {loop} -> 3 (equal endpoints) $end",
               "$scope module main $end", "$var wire 1 a d $end", "$upscope $end"]
        for i in range(3):
            vcd.extend([f"#{i}", "0a"])
            state = [{"identifier": "Verilog::$root.main.d", "value": "0"}]
            if samples:
                for name, bits in (("ebmc::$past1@1", previous), ("ebmc::$past2@2", "001")):
                    if name != omit:
                        state.append({"identifier": name, "value": bits[i]})
                        if not i or bits[i] != bits[i - 1]:
                            vcd.append(bits[i] + name)
            states.append(state)
        wave.read_text.return_value = "\n".join([*vcd, "#3", suffix])
        if extend:
            states.append(states[-1])
        evidence = f"bad: witness loop {loop} -> 3 (equal endpoints), bad frame 2"
        Aag(file, mapping, [], "main").replay(
            "bad", {"states": states, "loop_start": loop}, wave, word_bmc=word, stdout=evidence)

    def test_two_depths(self):
        self.replay()
        self.replay(word=True, samples=False)

    def test_mapping(self):
        with self.assertRaisesRegex(ValueError, "duplicate AIGER symbol"):
            self.replay(circuit=PAST.replace("b0 bad", "l0 other\nl0 ebmc::$past1@1\nb0 bad"))
        for old, new in (("->!0", "->0"), ("@2", "@3"), ("past2", "past1"),
                         ("@2", "@2[1]"), ("=2->", "=1->"), ("$past", "$other")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.replay(mapping=PAST_MAP.replace(old, new))
        for row in ("4 3 1", "4 3 4", "4 2"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.replay(circuit=PAST.replace("4 3", row))

    def test_instrumentation(self):
        for changes in (dict(samples=False), dict(word=True), dict(omit="ebmc::$past1@1"),
                        dict(previous="001"), dict(suffix="0ebmc::$past2@2"),
                        dict(suffix="0ebmc::$past3@1"), dict(loop=0)):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.replay(**changes)

    def test_word_endpoint_and_loop(self):
        # The bad output remains true at frame 3, but only frame 2 was certified.
        with self.assertRaisesRegex(ValueError, "certificate"):
            self.replay(word=True, samples=False, extend=True)
        for changes in (dict(loop=1), dict(circuit=PAST.replace("\n6\ni0", "\n7\ni0"))):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.replay(word=True, samples=False, **changes)


class MonitorReplayTest(unittest.TestCase):
    # d is constrained high. q starts at one and becomes !d, so !q first fails at 1.
    root = "Verilog::$root.main."
    circuit = f"""aag 2 1 1 0 0 1 1
2
4 3 1
5
2
i0 {root}d[0]
b0 {root}p
c0 {root}guard
"""
    raw = f"  {root}d=0->false (input)\n"
    mapping = raw + f"  {root}p::buechi_state=1->!0 (latch)\n"

    def replay(self, circuit=circuit, mapping=mapping, frames=2, hidden=None, data="1",
               duplicate=False):
        file, wave = Mock(), Mock()
        file.read_text.return_value = circuit
        model = Aag(file, mapping, [], "main")
        model.bind_monitors(circuit, self.raw, [self.root + "p"], [self.root + "guard"])
        vcd = ["$comment finite witness with proved total extension $end",
               "$scope module main $end", "$var wire 1 a d $end"]
        if hidden is not None:
            vcd.append("$var reg 1 q p::buechi_state $end")
        states = []
        for i in range(frames):
            vcd.extend([f"#{i}", data + "a"])
            state = [{"identifier": self.root + "d", "value": data}]
            if hidden:
                if duplicate and i == 0:
                    vcd.append("0q")
                vcd.append(hidden[i] + "q")
                state.append({"identifier": self.root + "p::buechi_state", "value": hidden[i]})
            states.append(state)
        wave.read_text.return_value = "\n".join(vcd)
        line = f"main.p: finite bad frame {frames-1} has an infinite extension by totality"
        model.replay(self.root + "p", {"states": states}, wave, stdout=line)

    def test_missing_and_reported(self):
        self.replay()
        self.replay(hidden="10")
        with self.assertRaisesRegex(ValueError, "duplicate monitor update"):
            self.replay(hidden="10", duplicate=True)
        with self.assertRaisesRegex(ValueError, "unexpected monitor declaration"):
            self.replay(hidden="")
        for data in ("00", "11"):
            with self.assertRaises(ValueError):
                self.replay(hidden=data)

    def test_monitor_map(self):
        for old, new in (("!0", "0"), ("=1->", "=2->"), ("p::", "other::"),
                         ("buechi_state", "buechi_state[1]"), ("buechi_state", "choice")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.replay(mapping=self.mapping.replace(old, new))
        with self.assertRaises(ValueError):
            self.replay(data="")

    def test_reset_guard_and_first_bad(self):
        for old, new in (("4 3 1", "4 3 4"), ("4 3 1", "4 3 0 0"), ("4 3 1", "4 3 2"),
                         ("4 3 1", "4 3"), ("4 3", "4 2"),
                         ("guard", "p"), ("5\n2\n", "5\n3\n"), ("5\n2\n", "5\n4\n")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.replay(circuit=self.circuit.replace(old, new))
        with self.assertRaisesRegex(ValueError, "before certified"):
            self.replay(frames=3)

    def test_result_evidence(self):
        line = "[main.p] always p: REFUTED\n"
        states = [{}] * 21
        props = {self.root + "p": {"status": "REFUTED", "trace": {"states": states}}}
        for text, rc in (("", 10), (2 * line, 10), (line.replace("p]", "x]"), 10),
                         (line.replace("REFUTED", "PROVED"), 10), (line, 0)):
            with self.subTest(text=text, rc=rc), self.assertRaises(ValueError):
                check_report(Mock(stdout=text, returncode=rc), props, "bmc")
        result = Mock(stdout=line, returncode=10)
        check_report(result, props, "bmc")
        states.append({})
        with self.assertRaisesRegex(ValueError, "out-of-bound"):
            check_report(result, props, "bmc")


class CaptureReplayTest(unittest.TestCase):
    # q' = d & K and bad = q & K. The guard forces d, and K is fixed at reset.
    root = "Verilog::$root.main."
    circuit = f"""aag 6 2 2 0 2 2 1
2
4
6 6 6
8 10
0
12
2
10 2 6
12 8 6
i0 {root}d[0]
i1 convert::input0[0]
b0 {root}keep
b1 {root}p
c0 {root}guard
"""
    raw = f"""  {root}d=0->false (input)
  {root}p.local=1->false (wire)
  convert::input0=1->false (input)
  {root}bus[0]=!0->false (wire)
  {root}bus[1]=true->false (wire)
"""
    mapping = raw + f"""  {root}p::buechi_capture=2->2 (latch)
  {root}p::buechi_state=3->4 (latch)
"""

    def model(self, circuit=circuit, mapping=mapping, raw=raw, owner="p"):
        file = Mock()
        file.read_text.return_value = circuit
        model = Aag(file, mapping, [], "main")
        model.bind_monitors(circuit, raw, [self.root + "keep", self.root + "p"],
                            [self.root + "guard"], capture_owner=self.root + owner if owner else None,
                            local_names={self.root + "p.local"})
        return model

    def replay(self, circuit=circuit, data="11", bus=None, monitor="", loop=None,
               extra="", inject=False, endpoint=1):
        model = self.model(circuit)
        marker = ("finite witness with proved total extension" if loop is None else
                  f"witness loop {loop} -> {len(data)-1} (equal endpoints)")
        cert = (f"finite bad frame {endpoint} has an infinite extension by totality" if loop is None
                else f"{marker}, bad frame {endpoint}")
        wave = [f"$comment {marker} $end", "$scope module main $end",
                "$var wire 1 a d $end", "$var wire 2 b bus $end"]
        if monitor:
            wave.append("$var reg 1 q p::buechi_state $end")
        states = []
        for i, d in enumerate(data):
            bits = bus or ("10" if d == "1" else "11")
            wave.extend([f"#{i}", d + "a", "b" + bits + " b"])
            state = [{"identifier": self.root + "d", "value": d},
                     {"identifier": self.root + "bus", "value": "2'b" + bits}]
            if monitor:
                wave.append(monitor[i] + "q")
                state.append({"identifier": self.root + "p::buechi_state", "value": monitor[i]})
            if inject:
                state.append({"identifier": self.root + "p::buechi_capture", "value": "1"})
            states.append(state)
        vcd = Mock()
        vcd.read_text.return_value = "\n".join(wave + [extra])
        trace = {"states": states[:endpoint+1]}
        if loop is not None:
            trace["loop_start"] = loop
        model.replay(self.root + "p", trace, vcd, stdout="main.p: " + cert)

    def test_constant_word_and_full_loop(self):
        self.replay()
        self.replay(monitor="01")
        self.replay(data="111", loop=1)
        with self.assertRaisesRegex(ValueError, "no fixed capture"):
            self.replay(data="111", loop=0)
        with self.assertRaisesRegex(ValueError, "constraint"):
            self.replay(data="110", loop=1)
        with self.assertRaisesRegex(ValueError, "no fixed capture"):
            self.replay(self.circuit.replace("12 8 6", "12 8 7"))

    def test_earliest_across_words(self):
        with self.assertRaisesRegex(ValueError, "before certified"):
            self.replay(data="111", endpoint=2)
        # K=0 fits the reported monitor and fails at 1. K=1 already fails at 0.
        alt = self.circuit.replace("10 2 6", "10 2 7").replace("12 8 6", "12 9 7")
        with self.assertRaisesRegex(ValueError, "before certified"):
            self.replay(alt.replace("\n12\n", "\n13\n"), monitor="01")

    def test_capture_evidence(self):
        for bus in ("00", "11", "1x"):
            with self.subTest(bus=bus), self.assertRaises(ValueError):
                self.replay(bus=bus)
        with self.assertRaises(ValueError):
            self.replay(monitor="00")
        with self.assertRaisesRegex(ValueError, "capture sample"):
            self.replay(inject=True)
        for text in ("$var reg 1 k p::buechi_capture $end", "1p::buechi_capture",
                     "$var reg 1 p::buechi_capture x $end", "0a"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.replay(extra=text)

    def test_typed_declaration_lanes(self):
        parent = self.root + "p"
        name = parent + ".local"
        symbols = {parent: ("    type:  verilog_sva_named_property", "", ""),
                   name: ("    type:  bool", "", "")}
        self.assertEqual(assertion_locals(symbols), {name})
        symbols[name] = ("    type:  unsignedbv\n      * width: 4", "", "")
        self.assertEqual(assertion_locals(symbols), {f"{name}[{i}]" for i in range(4)})
        for suffix in ("[0]", "[7]"):
            with self.assertRaisesRegex(ValueError, "declaration lanes"):
                self.model(mapping=self.mapping.replace(name, name + suffix),
                           raw=self.raw.replace(name, name + suffix))
        for lit in ("0", "!0"):
            raw = self.raw.replace("local=1", "local=0").replace("input0=1", "input0=0")
            with self.assertRaisesRegex(ValueError, "ambiguous declaration"):
                self.model(raw=raw.replace("d=0", "d=" + lit))

    def test_capture_isolation(self):
        for owner in (None, "keep", "missing"):
            with self.assertRaises(ValueError):
                self.model(owner=owner)
        for old, new in (("6 6 6", "6 6 0"), ("6 6 6", "6 4 6"), ("8 10", "8 10 8"),
                         ("10 2 6", "10 4 6"), ("\n0\n12", "\n6\n12"),
                         ("12\n2\n", "12\n6\n"), ("12\n2\n", "2\n2\n")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.model(self.circuit.replace(old, new))
        for old, new in (("capture=", "capture[1]="), ("capture=", "capture[4]="),
                         ("capture=2->2", "capture=2->!2"), ("p::", "keep::"),
                         ("local=1", "local=!1"), ("local=1", "local=0")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                self.model(mapping=self.mapping.replace(old, new))

    def test_mixed_width_decoy(self):
        # The scalar alone would match K, masking a truncated two-bit local.
        circuit = self.circuit.replace("6 2 2", "8 4 2").replace("4\n6 6 6", "4\n14\n16\n6 6 6")
        circuit += "i2 convert::input1[0]\ni3 convert::input2[0]\n"
        extra = "".join(f"  {self.root}p.wide[{i}]={6+i}->false (wire)\n"
                        f"  convert::input{i+1}={6+i}->false (input)\n" for i in range(2))
        file = Mock()
        file.read_text.return_value = circuit
        model = Aag(file, self.mapping + extra, [], "main")
        with self.assertRaisesRegex(ValueError, "capture width differs"):
            model.bind_monitors(circuit, self.raw + extra, [self.root + "keep", self.root + "p"],
                                [self.root + "guard"], capture_owner=self.root + "p",
                                local_names={self.root + "p." + n for n in ("local", "wide[0]", "wide[1]")})


if __name__ == "__main__":
    unittest.main()
