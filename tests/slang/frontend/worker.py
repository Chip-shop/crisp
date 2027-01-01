#!/usr/bin/env python3
"""Frontend selection belongs to the resident design, never a check."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

worker = [str(Path(sys.argv[1]).resolve()), "--resident-worker"]
strict = ["--frontend", "slang-strict"]
relaxed = ["--frontend", "slang"]
check = {"op": "check", "args": ["--bound", "2"]}
canary = ["frontend/main.sv", "-D", "ATTRIBUTE"]


def run(options, *requests):
    result = subprocess.run(worker + options, check=True, capture_output=True,
                            text=True, input="".join(json.dumps(r) + "\n" for r in requests))
    replies = list(map(json.loads, result.stdout.splitlines()))
    assert len(replies) == len(requests)
    assert all(r["worker_state"] == "clean" for r in replies)
    return replies


def design(options, *args):
    return {"op": "open_design", "args": options + list(args)}


for invalid in [strict + strict, strict + relaxed, ["--frontend", "other"]]:
    assert subprocess.run(worker + invalid, capture_output=True, input=b"").returncode == 1
    assert run([], design(invalid, "frontend/main.sv"))[0]["error"]["kind"] == "bad-request"

for fixed in (True, False):
    start = strict if fixed else []
    selected = [] if fixed else strict
    clash, gap, opened, late, result = run(
        start, design(selected + relaxed, "frontend/main.sv"),
        design(selected + canary), design(selected, "frontend/main.sv"),
        dict(check, args=relaxed), check)
    assert clash["error"]["kind"] == late["error"]["kind"] == "bad-request"
    assert gap["exit_code"] == 2 and "unused compilation-unit checker" in gap["error"]["message"]
    assert opened["protocol"] == 1
    assert result["properties"][0]["status"] == "PROVED_WITH_BOUND"

    with tempfile.TemporaryDirectory(dir=".") as tmp:
        log = Path(tmp) / "open.log"
        opened, result = run(relaxed if fixed else [],
                             dict(design(([] if fixed else relaxed) + canary), log=str(log)), check)
        assert opened["ok"] and result["exit_code"] == 0
        assert log.read_text().count("using --frontend ebmc") == 1


# The frozen design supplies names and the clock. Delays and expressions
# use the ordinary assertion lowerer. A rejected request leaves no labels.
def inject(body):
    item = "probe: assert property (@(posedge clk) " + body + ");"
    return dict(check, inject=[{"module": "main", "item": item}])


opened, scoped, clock, effect, cost, proved, refuted = run(
    strict, design([], "frontend/main.sv"),
    inject("main.data"), inject("data |-> @(posedge data) y"),
    inject("$random"), inject("data |-> ##[1:4097] y"),
    inject("data |-> ##1 !(y ^ data)"), inject("data |-> ##1 (y ^ data)"))
assert opened["ok"]
assert scoped["error"]["kind"] == clock["error"]["kind"] == "bad-request"
assert "system call in injected property" in effect["error"]["message"]
assert "temporal nesting deeper than 4096 cycles" in cost["error"]["message"]
assert proved["properties"][-1]["status"] == "PROVED_WITH_BOUND"
assert refuted["properties"][-1]["status"] == "REFUTED"

# The proxy must retain declaration defaults even for compound operands.
opened, cold, wrong, unavailable, warm = run(
    strict, design([], "frontend/history.sv"),
    inject("(!a || ($past(a) && !$past(!a) && $past(count) == 5)) && "
           "$past(count, 2) == 5"),
    inject("!a || $past(count, 2) == 0"), inject("$past(!saved)"),
    inject("1'b1 |=> $past(saved) == saved"))
assert opened["ok"]
assert [p["status"] for p in cold["properties"]] == ["PROVED_WITH_BOUND"] * 2
assert wrong["properties"][-1]["status"] == "REFUTED"
assert "nonconstant cold sample" in unavailable["error"]["message"]
assert warm["properties"][-1]["status"] == "PROVED_WITH_BOUND"

# Injection inherits the frozen default unless a check supplies its own.
opened, inherited, override = run(
    strict, design([], "m2-sampling/default.sv"),
    inject("!rst"), inject("disable iff (1'b0) !rst"))
assert opened["ok"]
assert inherited["properties"][-1]["status"] == "PROVED_WITH_BOUND"
assert override["properties"][-1]["status"] == "REFUTED"

# A deferred assumption refers to a supplier outside the initial goal.
# Its driver must return on demand. The cut and injected assumptions must
# disappear between checks on the same snapshot.
with tempfile.TemporaryDirectory(dir=".") as tmp:
    source = Path(tmp) / "cone.sv"
    source.write_text(r"""
module leaf(output wire y);
  assign y = 1'b1;
endmodule
module main(input wire clk, x, d);
  wire w, z;
  leaf src(w);
  leaf other(z);
  bit saved = 1;
  always_ff @(posedge clk) saved <= 1;
  state_check: assert property (@(posedge clk) saved);
  function automatic logic mask(input logic v); mask = v; endfunction
  wrapped: assert property (@(posedge clk) disable iff (mask(d)) !d);
  only: assume property (@(posedge clk) x == src.y);
  good: assert property (@(posedge clk) x);
  bad: assert property (@(posedge clk) !x);
  direct: assert property (@(posedge clk) z);
  opposite: assert property (@(posedge clk) !z);
  local_check: assert property (@(posedge clk) d);
endmodule
""")

    def goal(name, *extra):
        return dict(op="check", args=["--new-ic3", "--coi", "--coi-lazy-assumptions",
                                     "--property", "main." + name, *extra])

    log = Path(tmp) / "refine.log"
    given = {"module": "main", "item": "given: assume property (@(posedge clk) d);"}
    hit = Path(tmp) / "hit.log"
    miss = Path(tmp) / "miss.log"
    opened, refined, bad, cut, whole, opposite, pinned, free, state_cut, state, glob, wrapped = run(
        strict, design(["--lazy-elaboration"], str(source)),
        dict(goal("good"), log=str(log)), goal("bad"),
        goal("direct", "--cutpoint", "main.z"), dict(goal("direct"), log=str(miss)),
        dict(goal("opposite"), log=str(hit)),
        dict(goal("local_check"), inject=[given]), goal("local_check"),
        goal("state_check", "--cutpoint", "main.saved"), goal("state_check"),
        goal("direct", "--cutpoint", "main.z*"), goal("wrapped"))
    assert opened["ok"]
    assert "Reusing resident cone" in hit.read_text()
    assert "Reusing resident cone" not in miss.read_text()
    assert "Slang cone: 1 boundary signals" in log.read_text()
    assert [p["name"] for p in whole["properties"] if p["status"] != "ASSUMED"] == ["main.direct"]
    for reply, name, expected in [(refined, "good", "PROVED"), (bad, "bad", "REFUTED"),
                                  (cut, "direct", "REFUTED"), (whole, "direct", "PROVED"),
                                  (opposite, "opposite", "REFUTED"),
                                  (pinned, "local_check", "PROVED"), (free, "local_check", "REFUTED"),
                                  (state_cut, "state_check", "REFUTED"), (state, "state_check", "PROVED"),
                                  (glob, "direct", "REFUTED"), (wrapped, "wrapped", "PROVED")]:
        assert reply["ok"], reply
        [result] = [p for p in reply["properties"] if p["name"] == "main." + name]
        assert result["status"] == expected, reply
        if expected == "REFUTED":
            assert result["witness_certificate"] == "LASSO"

    # A temporal sibling with the same operands can be outside the supported
    # fragment. It must not be lowered for the combinational proof.
    source.write_text(source.read_text().replace("  direct:", """
  historical: assert property (@(posedge clk) 1'b1 |=> $past(z));
  direct:"""))
    opened, proof = run(strict, design(["--lazy-elaboration"], str(source)), goal("direct"))
    assert opened["ok"] and proof["ok"], (opened, proof)
    assert next(p for p in proof["properties"] if p["name"] == "main.direct")["status"] == "PROVED"

# A discarded pull net must not supply a constant on the predicate slice.
with tempfile.TemporaryDirectory(dir=".") as tmp:
    source = Path(tmp) / "pull.sv"
    for bit in (0, 1):
        source.write_text(f"""module child(input logic clk, output tri{bit} y);
  assign y = 1'b{1-bit};
endmodule
module top(input logic clk, input logic rstn);
  tri{bit} w;
  child u(.clk(clk), .y(w));
  p_unsound: assert property (@(posedge clk) disable iff (!rstn) (w == 1'b{bit}));
endmodule
""")
        opened, result = run(strict, design(["--lazy-elaboration"], str(source)),
                             dict(op="check", args=["--ic3", "--coi", "--coi-lazy-assumptions",
                                                    "--buechi", "--property", "top.p_unsound"]))
        assert opened["ok"] and result["ok"], (opened, result)
        assert result["properties"][0]["status"] == "REFUTED", result

# A free input can block induction from an unreachable state. Its
# constraint needs one deferred predicate and that predicate's driver.
with tempfile.TemporaryDirectory(dir=".") as tmp:
    source = Path(tmp) / "step.sv"
    source.write_text("""
module source(output wire y);
  assign y = 1'b1;
endmodule
module main(input bit clk, data);
  wire y; source s(y);
  bit pending = 0, bad = 0;
  always_ff @(posedge clk) begin
    pending <= 0;
    bad <= pending && data;
  end
  guard: assume property (@(posedge clk) !s.y || !data);
  safe: assert property (@(posedge clk) !bad);
endmodule
""")
    log = Path(tmp) / "step.log"
    opened, step = run(strict, design(["--lazy-elaboration"], str(source)),
                       dict(op="check", args=["--k-induction", "--bound", "1", "--coi-seed",
                                              "--coi-lazy-assumptions", "--property", "main.safe"],
                            log=str(log)))
    assert opened["ok"] and step["ok"], (opened, step)
    assert next(p for p in step["properties"] if p["name"] == "main.safe")["status"] == "PROVED"
    text = log.read_text()
    assert "SAT: inductive proof failed" in text
    assert text.count("Slang cone:") == 3
    assert "Slang cone: 1 boundary signals" in text and "Slang cone: 0 boundary signals" in text
