"""Offline failure controls for cover admission and original-hit replay."""
import copy
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from cover_evidence import Aag, NATIVE, ROOT, certificate, check_labels, check_twin, twin, validate


SOURCE = """module main(input wire clk, go, stop);
  keep: assert property (@(posedge clk) !stop);
  guard: assume property (@(posedge clk) !stop);
  reach: cover property (@(posedge clk) go);
endmodule
"""
PREFIX = ROOT + "main."
COVER = PREFIX + "reach"
DUAL, KINDS = twin(SOURCE, "main")


class CoverTest(unittest.TestCase):
    def setUp(self):
        # go drives the bad output, and !stop is the assumption.
        aag = Mock()
        aag.read_text.return_value = f"""aag 2 2 0 0 0 2 1
2
4
4
2
5
i0 {PREFIX}go[0]
i1 {PREFIX}stop[0]
b0 {PREFIX}keep
b1 {COVER}
c0 {PREFIX}guard
"""
        self.model = Aag(aag, "", [], "main")
        self.original = {
            PREFIX + "keep": {"status": "PROVED up to bound 3"},
            PREFIX + "guard": {"status": "ASSUMED"},
            COVER: {"status": "PROVED", "trace": {"states": [[
                {"identifier": PREFIX + "go", "value": "1"},
                {"identifier": PREFIX + "stop", "value": "0"}]]}},
        }
        self.other = copy.deepcopy(self.original)
        self.other[COVER]["status"] = "REFUTED"

    wave = """$comment finite witness with proved total extension $end
$scope module main $end
$var wire 1 a go $end
$var wire 1 b stop $end
$upscope $end
#0
1a
0b
"""

    def validate(self):
        def receipt(path):
            if path.suffix == ".vcd":
                return self.wave
            return "main.reach: finite bad frame 0 has an infinite extension by totality\n"

        with patch.object(Path, "read_text", receipt), patch.object(Path, "exists", return_value=False):
            return validate(Path("."), NATIVE, 3, KINDS, self.model, self.model, self.original, self.other)

    def test_hit(self):
        self.assertEqual(self.validate()[COVER], ("hit", 0))

    def test_miss(self):
        self.original[COVER] = {"status": "REFUTED up to bound 3"}
        self.other[COVER] = {"status": "PROVED up to bound 3"}
        self.assertEqual(self.validate()[COVER], ("bounded miss", 3))
        self.other[COVER]["status"] = "PROVED up to bound 4"
        with self.assertRaises(ValueError):
            self.validate()

    def test_corrupt_original_only(self):
        self.original[COVER]["trace"]["states"][0][0]["value"] = "0"
        with self.assertRaisesRegex(ValueError, "prefix"):
            self.validate()

    def test_corrupt_dual_only(self):
        self.other[COVER]["trace"]["states"][0][0]["value"] = "0"
        with self.assertRaisesRegex(ValueError, "prefix"):
            self.validate()

    def test_finite_wave(self):
        original = self.wave
        for self.wave in (original.partition("#0")[0], original.replace("1a", "0a")):
            with self.assertRaises(ValueError):
                self.validate()

    def test_free_reset_must_be_concrete(self):
        aag = Mock()
        aag.read_text.return_value = f"""aag 1 0 1 0 0 2
2 2 2
0
3
l0 {PREFIX}stop
b0 {PREFIX}keep
b1 {COVER}
"""
        self.model = Aag(aag, "", [], "main")
        self.validate()
        for report in (self.original, self.other):
            item = report[COVER]["trace"]["states"][0][1]
            item["value"] = ""
            with self.assertRaisesRegex(ValueError, "empty witness"):
                self.validate()
            item["value"] = "0"

    def test_certificate(self):
        wave = Mock()
        wave.read_text.return_value = "$comment witness loop 2 -> 7 (equal endpoints) $end"
        line = "main.reach: witness loop 2 -> 7 (equal endpoints), bad frame 1"
        trace = {"loop_start": 2}
        certificate(line, "main.reach", trace, wave, 1)
        for bad in (line.replace("2 ->", "3 ->"), line.replace("7", "6"), line.replace("frame 1", "frame 0"),
                    line + "\n" + line,
                    "main.reach: finite bad frame 1 has an infinite extension by totality"):
            with self.assertRaises(ValueError):
                certificate(bad, "main.reach", trace, wave, 1)

    def test_export_labels(self):
        text = "b0 keep\nc0 guard\nc\nc0 comment\n"
        check_labels(text, ["keep"], ["guard"])
        for bad in ("b0 keep\nc\nc0 guard\n", text.replace("c0", "c1"), text.replace("b0 keep\n", "")):
            with self.assertRaisesRegex(ValueError, "labels"):
                check_labels(bad, ["keep"], ["guard"])

    def test_dropped_assumption(self):
        self.original[COVER]["trace"]["states"][0][1]["value"] = "1"
        with self.assertRaises(ValueError):
            self.validate()

    def test_incomplete_trace(self):
        self.original[COVER]["trace"]["states"].clear()
        with self.assertRaises(ValueError):
            self.validate()

    def test_strong_only(self):
        check_twin(SOURCE, DUAL, "main")
        for changed in (DUAL.replace("strong(go)", "(go)"), DUAL.replace("!stop", "stop")):
            with self.assertRaisesRegex(ValueError, "strong dual"):
                check_twin(SOURCE, changed, "main")

    def test_pending_sequence(self):
        for body in ("go ##[1:$] stop", "go ##1 stop", "s_eventually go"):
            with self.assertRaisesRegex(ValueError, "unsupported cover body"):
                twin(SOURCE.replace("clk) go", "clk) " + body), "main")


if __name__ == "__main__":
    unittest.main()
