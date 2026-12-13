"""Mutation checks for fixed-array witnesses and hidden AIGER choices."""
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


if __name__ == "__main__":
    unittest.main()
