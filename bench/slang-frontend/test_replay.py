"""Mutation checks for driver and fixed-array witnesses and hidden AIGER choices."""
import unittest
from unittest.mock import Mock

from differential import Aag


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


if __name__ == "__main__":
    unittest.main()
