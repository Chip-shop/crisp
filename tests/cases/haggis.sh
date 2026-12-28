#!/usr/bin/env bash
set -Eeuo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-$root/build}/crisp-haggis.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$work"
export CRISP_HAGGIS="$PWD/haggis" CRISP_ROOT="$root"
cat > handshake.sv <<'EOF'
module consumer(input clk, rst, valid, ready, input [3:0] data);
    same_word: assert property (@(posedge clk) disable iff (rst)
        valid && !ready |=> valid && data == $past(data));
endmodule

module handshake_top(input clk, rst, ready, push, input [3:0] word);
    reg valid;
    reg [3:0] data;
    always @(posedge clk)
        if (rst) valid <= 0;
        else if (!valid || ready) begin
            valid <= push;
            data <= word;
        end
    consumer u_consumer(clk, rst, valid, ready, data);
endmodule
EOF
cat > haggis <<'PY'
#!/usr/bin/env python3
import json, os, shutil, sys
from pathlib import Path

case = os.environ["CASE"]
root = Path(os.environ["CRISP_ROOT"])
_, command, flag, path, output, directory = sys.argv
assert (command, flag, output) == ("synthesize", "--request", "--out")
request, out = Path(path), Path(directory)
scratch = request.parent
assert scratch.is_absolute() and request.name == "haggis-request.json" and out == scratch / "haggis-out"
r = json.loads(request.read_text())
assert r.keys() == {"version", "design", "options", "tools", "workdir", "targets"}
assert r["version"] == 2 and Path(r["workdir"]) == scratch / "haggis-work"
local = case in ("local", "refuted")
fixture, top, labels = {
    "local": ("resident", "resident_top", ["p_three"]),
    "refuted": ("resident", "resident_top", ["p_three"]),
    "blame": ("resident", "resident_top", ["p_three"]),
    "unknown": ("spurious", "even_top", ["p_even"]),
    "unlowered": ("clocks", "two_clocks", ["p_a", "p_b"]),
    "constant": ("constant", "undriven_temporal", ["p_stable"]),
    "partial": ("two", "two_top", ["p_one", "p_two"]),
    "multiple": ("two", "two_top", ["p_one", "p_two"]),
}.get(case, ("handshake", "handshake_top", ["same_word"]))
handshake = fixture == "handshake"
source = Path.cwd() / "handshake.sv" if handshake else root / f"tests/cases/veval-{fixture}.sv"
if case == "constant": source = root / "tests/cases/undriven-temporal.sv"
assert r["design"] == dict(top=top, files=[str(source)],
    includes=[str(root / "tests/cases")] if handshake else [], defines=["CHECK", "WIDTH=4"] if handshake else [],
    clock="clk" if handshake else None, reset=dict(signal="rst", active_low=False) if handshake else None, relaxed=True), r
seconds = r["options"]["timeout_seconds"]
assert type(seconds) is int and 1 <= seconds <= 30
assert r["options"] == dict(timeout_seconds=seconds, jobs=4, max_depth=4, max_rounds=16)
tools = r["tools"]
assert Path(tools["crisp"]) == root / "build/crisp"
assert Path(tools["ebmc"]).is_absolute() and os.access(tools["ebmc"], os.X_OK)
assert tools["verilator"] == shutil.which("verilator")
assert tools.keys() == {"crisp", "ebmc", "verilator"}
assert len(r["targets"]) == len(labels), r
for t, label in zip(r["targets"], labels):
    assert t.keys() == {"property", "instance", "product", "wrapper", "label", "local_cex_vcd"}
    if case == "unlowered":
        assert t["property"] == f"{top}.{label}" and all(not v for k, v in t.items() if k != "property")
        continue
    if case == "constant":
        assert t["property"] == f"{top}.{label}"
        continue
    child = "u_consumer" if handshake else "u_child"
    assert t["property"] == f"{top}.{child}.{label}" and t["instance"] == f"{top}.{child}", t
    product = Path(t["product"])
    assert product.parent == scratch / "veval" and t["label"] == label
    assert f"module {t['wrapper']}(" in product.read_text() and f"{label}: assert" in product.read_text()
    if local:
        vcd = Path(t["local_cex_vcd"])
        assert vcd.parent.parent == scratch / "veval" and vcd.name == "0.vcd" and "$enddefinitions" in vcd.read_text()
    else:
        assert t["local_cex_vcd"] == ""

out.mkdir(exist_ok=True)
def candidate(t):
    name = t["property"]
    target = dict(name="target", goal=name, mode="kind", depth=2, cuts=[], uses=[])
    return dict(property=name, verdict="plan", detail="interface contract", violation_cex="",
                plan=dict(goal=name, contract_sv="", obligations=[target]))

goal = candidate(r["targets"][0])
result = dict(version=2, goals=[goal])
if case in ("unknown", "local"): goal["verdict"] = "unknown"
if case == "unlowered": result["goals"] = []
if case == "multiple":
    second = candidate(r["targets"][1])
    second["plan"]["obligations"][0]["mode"] = "pdr"
    result["goals"].append(second)
    for entry in result["goals"]: del entry["plan"]["obligations"][0]["depth"]
if case in ("refuted", "constant", "escape-witness", "no-witness"):
    goal.update(verdict="refuted", violation_cex="violation.cex")
    (out / "violation.cex").write_text("trace\n")
    if case == "escape-witness": goal["violation_cex"] = "../escape"
    if case == "no-witness": goal["violation_cex"] = ""
if goal["verdict"] != "plan":
    del goal["plan"]
elif handshake:
    plan = goal["plan"]
    plan["contract_sv"] = "plans/0/contract.sv"
    path = out / plan["contract_sv"]
    path.parent.mkdir(parents=True)
    sv = """module monitor(input clk, rst);
    wire valid = handshake_top.u_consumer.valid;
    wire ready = handshake_top.u_consumer.ready;
    wire [3:0] data = handshake_top.u_consumer.data;
    c0: assert property (@(posedge clk) disable iff (rst)
        valid && !ready |=> valid && data == $past(data));
endmodule
bind handshake_top monitor haggis_c0(clk, rst);
"""
    if case == "bogus": sv = sv.replace("valid && !ready |=> valid && data == $past(data)", "1'b0")
    if case == "assume": sv = sv.replace("endmodule", "bad: assume property (@(posedge clk) !valid); endmodule")
    path.write_text(sv)
    target = plan["obligations"][0]
    target.update(uses=["c0"], cuts=["u_consumer.valid", "u_consumer.data"])
    lemma = dict(name="c0", goal=f"{top}.haggis_c0.c0", mode="kind", depth=2, cuts=[], uses=[])
    plan["obligations"].insert(0, lemma)
    if case == "forged": goal.update(verdict="proved", certified=True)
    if case == "mismatch": plan["goal"] = lemma["goal"]
    if case == "empty": plan["obligations"] = []
    if case == "duplicate-name": target["name"] = "c0"
    if case == "forward": lemma["uses"] = ["target"]
    if case == "cycle": target["uses"] = ["target"]
    if case == "mode": target["mode"] = "bmc"
    if case == "depth": target["depth"] = 0
    if case == "cuts": target["cuts"] = [1]
    if case == "bad-cut": target["cuts"] = ["u_consumer.missing"]
    if case == "escape": plan["contract_sv"] = "../escape"
    if case == "absolute": plan["contract_sv"] = str(path)
    if case == "absent": path.unlink()
    if case == "symlink":
        path.unlink()
        path.symlink_to(request)
if case in ("escape", "escape-witness"): (out.parent / "escape").write_text("outside")
if case == "unexpected": goal["property"] = "other"
if case == "duplicate": result["goals"].append(goal)
if case == "version": result["version"] = "2"
(out / "result.json").write_text(json.dumps(result))
if case == "failure":
    print("  unvalidated  proved  ")
    sys.exit(9)
sys.exit({"refuted": 3, "unknown": 2}.get(goal["verdict"], 0))
PY
chmod +x haggis

run() {
    local expected=$1 status=0
    CASE=$2 "$root/build/crisp" test.salt >out 2>err || status=$?
    if [[ $status != "$expected" ]]; then
        echo "$2 expected $expected, got $status" >&2
        cat out err >&2
        exit 1
    fi
}
trap 'cat out err >&2' ERR
salt() {
    printf '[resource]\nthread 8\ntimeout 30\n[files]\n%s/tests/cases/veval-%s.sv\n[design]\ntop %s\n' "$root" "$1" "$2" >test.salt
    cat >>test.salt
}
dest=crisp-out/test/haggis
salt resident resident_top <<'EOF'
[options]
mode kind
depth 5
veval on
haggis only
EOF
run 3 local
grep -Fq 'proved in resident_top.u_child (veval)' out
grep -Fq 'resident_top.u_child.p_three  unknown' out
grep -Fq '1 task, 2 proved, 0 passed, 0 refuted, 1 unknown' out
run 1 refuted
grep -Eq "resident_top.u_child.p_three  refuted .*$dest/violation.cex" out
[[ -s $dest/violation.cex ]]

cat >test.salt <<EOF
[resource]
thread 8
timeout 30
[files]
handshake.sv
[design]
top handshake_top
clock clk
reset rst high
include $root/tests/cases
define CHECK
define WIDTH 4
[options]
mode kind
depth 5
haggis only
EOF
name=handshake_top.u_consumer.same_word
proof=$dest/plans/0/proof.salt
report=$dest/compose-0/compose-report.md
run 0 plain
grep -Fq "$name  proved" out
grep -Fq 'target uses c0' "$report"
grep -Fq 'u_consumer.data:4 net' "$report"
[[ ! -e $dest/compose-0/cert ]]
run 3 bogus
grep -Fq 'obligation c0  refuted' out
grep -Fq "$name  unknown" out
grep -Fq 'haggis: plan did not compose' out
sed -i 's/haggis only/haggis on/' test.salt
run 0 bogus
grep -Fq "$name  proved" out
grep -Fq 'plan did not compose' "$(sed -n 's/^  progress  //p' out)"
sed -i 's/haggis on/haggis only/' test.salt
echo 'certify on' >>test.salt
run 0 certified
cert=$dest/compose-0/cert/$name
grep -Fq "$name  proved" out
grep -Fq "certificate  $name  VERIFIED SAFE  $cert" out
grep -Fxq 'VERIFIED SAFE' "$cert/vmc-check.log"
progress=$(sed -n 's/^  progress  //p' out)
[[ $(grep -c '^final' "$progress") == 1 && $(grep -c '^certificate' "$progress") == 1 ]]
[[ -s $cert/manifest.json && -s $dest/result.json && -s $proof ]]
"$root/build/crisp" "$proof" >replay
grep -Fq "$name  proved (composed)" replay
grep -Fq "certificate  $name  VERIFIED SAFE" replay
CRISP_VMC_CHECK=/bin/false run 3 rejected
grep -Fq 'certificate did not verify' out
grep -Fq 'Verdict: **unknown**' "$report"
grep -Fq "$name  unknown" out
for bad in bogus assume bad-cut mismatch empty duplicate-name forward cycle mode depth cuts escape absolute symlink absent; do
    run 3 "$bad"
    grep -Fq "$name  unknown" out
    grep -Fq 'haggis: plan did not compose' out
    if grep -Fq 'VERIFIED SAFE' out; then exit 1; fi
    case $bad in
        assume) grep -Fq 'contract changed the design assumptions' out ;;
        mismatch) grep -Fq 'plan.goal does not match property' out ;;
        escape|absolute|symlink|absent) grep -Fq 'invalid Haggis contract_sv' out ;;
    esac
done
for bad in forged no-witness escape-witness unexpected duplicate version failure; do
    run 2 "$bad"
    case $bad in
        no-witness) grep -Fq 'missing Haggis violation_cex' err ;;
        escape-witness) grep -Fq 'invalid Haggis violation_cex' err ;;
        forged|unexpected|duplicate) grep -Fq 'unexpected goal in Haggis result.json' err ;;
        version) grep -Fq 'invalid Haggis v2 result.json' err ;;
        failure) grep -Fq 'Haggis failed (exit 9)' err ;;
    esac
    if grep -Eq 'VERIFIED SAFE|  proved  ' out || [[ -e $dest ]]; then exit 1; fi
done

salt resident resident_top <<'EOF'
[options]
properties resident_top.u_child.p_three
certify on
haggis only
EOF
run 1 blame
grep -Fq 'certificate  resident_top.u_child.p_three  VERIFIED CEX' out
grep -Fq '1 task, 0 proved, 0 passed, 1 refuted' out

salt spurious even_top <<'EOF'
[options]
mode kind
depth 5
haggis on
EOF
run 0 unknown
grep -Fq 'even_top.u_child.p_even  proved' out

# Lowering fails on two sampling clocks. Both omitted goals must still reach EBMC.
salt clocks two_clocks <<'EOF'
[options]
frontend native
haggis on
EOF
run 0 unlowered
grep -Fq '1 task, 2 proved' out

# An omitted goal needs a whole-design certificate. The plugin proof must be counted exactly once.
salt two two_top <<'EOF'
[options]
mode kind
depth 5
properties two_top.u_child.*
certify on
haggis on
EOF
run 0 partial
grep -Fq "certificate  two_top.u_child.p_one  VERIFIED SAFE  $dest/compose-0/cert/" out
grep -Fq 'certificate  two_top.u_child.p_two  VERIFIED SAFE  crisp-out/test/cert/' out
grep -Fq '1 task, 2 proved' out
[[ ! -e crisp-out/test/cert/two_top.u_child.p_one ]]
run 0 multiple
grep -Fq '1 task, 2 proved' out
[[ -s $dest/compose-0/cert/two_top.u_child.p_one/manifest.json ]]
[[ -s $dest/compose-1/cert/two_top.u_child.p_two/manifest.json ]]

salt two two_top <<'EOF'
[options]
mode compose
goal two_top.u_child.p_one
haggis on
EOF
run 2 compose
grep -Fq 'mode compose requires haggis off' err

# The plugin would let the undriven input change between cycles.
cat >test.salt <<EOF
[resource]
thread 8
timeout 30
[files]
$root/tests/cases/undriven-temporal.sv
[design]
top undriven_temporal
[options]
properties undriven_temporal.p_stable
undriven const
mode kind
depth 5
haggis only
EOF
run 3 constant
grep -Fq 'haggis: refutation incompatible with undriven const' out
sed -i 's/haggis only/haggis on/' test.salt
run 0 constant
grep -Fq 'undriven_temporal.p_stable  proved' out
echo 'Haggis v2 cases passed.'
