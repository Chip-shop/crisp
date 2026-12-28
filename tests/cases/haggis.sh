#!/usr/bin/env bash
set -Eeuo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-$root/build}/crisp-haggis.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$work"
export CRISP_HAGGIS="$PWD/haggis" CRISP_ROOT="$root"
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
cert = not local and case not in ("unknown", "unlowered")
fixture, top, labels = {
    "local": ("resident", "resident_top", ["p_three"]),
    "refuted": ("resident", "resident_top", ["p_three"]),
    "unknown": ("spurious", "even_top", ["p_even"]),
    "unlowered": ("clocks", "two_clocks", ["p_a", "p_b"]),
    "partial": ("two", "two_top", ["p_one", "p_two"]),
}.get(case, ("reset", "reset_top", ["p_small"]))
reset = fixture == "reset"
assert r["design"] == dict(top=top, files=[str(root / f"tests/cases/veval-{fixture}.sv")],
    includes=[str(root / "tests/cases")] if reset else [], defines=["NO_CONTRACT", "WIDTH=4"] if reset else [],
    clock="clk" if reset else None, reset=dict(signal="rst", active_low=False) if reset else None, relaxed=True), r
seconds = r["options"]["timeout_seconds"]
assert type(seconds) is int and 1 <= seconds <= 30
assert r["options"] == dict(certify=cert, timeout_seconds=seconds, jobs=4, max_depth=4, max_rounds=16)
tools = r["tools"]
assert Path(tools["crisp"]) == root / "build/crisp"
assert Path(tools["ebmc"]).is_absolute() and os.access(tools["ebmc"], os.X_OK)
assert tools["verilator"] == shutil.which("verilator")
assert tools["vmc_check"] == (shutil.which(os.environ.get("CRISP_VMC_CHECK", "vmc-check")) if cert else None)
assert len(r["targets"]) == len(labels), r
for t, label in zip(r["targets"], labels):
    assert t.keys() == {"property", "instance", "product", "wrapper", "label", "local_cex_vcd"}
    if case == "unlowered":
        assert t["property"] == f"{top}.{label}" and all(not v for k, v in t.items() if k != "property")
        continue
    assert t["property"] == f"{top}.u_child.{label}" and t["instance"] == f"{top}.u_child", t
    product = Path(t["product"])
    assert product.parent == scratch / "veval" and t["label"] == label
    assert f"module {t['wrapper']}(" in product.read_text() and f"{label}: assert" in product.read_text()
    if local:
        vcd = Path(t["local_cex_vcd"])
        assert vcd.parent.parent == scratch / "veval" and vcd.name == "0.vcd" and "$enddefinitions" in vcd.read_text()
    else:
        assert t["local_cex_vcd"] == ""

out.mkdir(exist_ok=True)
goal = dict(property=r["targets"][0]["property"], verdict="proved", certified=cert,
            detail="interface contract", violation_cex=None)
result = dict(version=2, goals=[goal])
if cert:
    (out / "proofs").mkdir()
    goal.update(lean_log="proofs/lean.log", proof_salt="proofs/proof.salt", contract_sv="proofs/contract.sv")
    for key in ("proof_salt", "contract_sv"):
        (out / goal[key]).write_text("mock replay\n")
    (out / goal["lean_log"]).write_text("VERIFIED SAFE\n")
if case in ("unknown", "local"): goal["verdict"] = "unknown"
if case == "unlowered": result["goals"] = []
if case == "refuted":
    goal.update(verdict="refuted", violation_cex="violation.cex")
    (out / "violation.cex").write_text("trace\n")
if case == "uncertified": goal["certified"] = False
if case == "rejected": (out / goal["lean_log"]).write_text("REJECTED\n")
if case == "no-plan": goal["proof_salt"] = None
if case == "no-witness": goal.update(verdict="refuted", certified=False, violation_cex="")
if case == "missing": del goal["lean_log"]
if case == "empty": (out / goal["lean_log"]).write_text("")
if case == "escape":
    (out.parent / "escape").touch()
    goal["violation_cex"] = "../escape"
if case == "absolute": goal["contract_sv"] = str(out / goal["contract_sv"])
if case == "symlink":
    (out / "link").symlink_to(request)
    goal["proof_salt"] = "link"
if case == "absent": goal["lean_log"] = "missing.log"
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

salt reset reset_top <<EOF
clock clk
reset rst high
include $root/tests/cases
define NO_CONTRACT
define WIDTH 4
[options]
certify on
haggis only
EOF
run 0 certified
grep -Fq 'reset_top.u_child.p_small  proved' out
grep -Fq 'certificate  reset_top.u_child.p_small  VERIFIED SAFE  haggis' out
[[ -s $dest/result.json && -s $dest/proofs/lean.log ]]
for bad in uncertified missing empty rejected no-plan no-witness escape absolute symlink absent \
           unexpected duplicate version failure; do
    run 2 "$bad"
    case $bad in
        uncertified|missing|empty|rejected) grep -Fq 'requires certified=true and VERIFIED SAFE in lean_log' err ;;
        no-plan) grep -Fq 'missing Haggis proof_salt' err ;;
        no-witness) grep -Fq 'missing Haggis violation_cex' err ;;
        escape) grep -Fq 'invalid Haggis violation_cex' err ;;
        absolute) grep -Fq 'invalid Haggis contract_sv' err ;;
        symlink) grep -Fq 'invalid Haggis proof_salt' err ;;
        absent) grep -Fq 'invalid Haggis lean_log' err ;;
        unexpected|duplicate) grep -Fq 'unexpected goal in Haggis result.json' err ;;
        version) grep -Fq 'invalid Haggis v2 result.json' err ;;
        failure) grep -Fq 'Haggis failed (exit 9)' err ;;
    esac
    if grep -Eq 'VERIFIED SAFE|  proved  ' out || [[ -e $dest ]]; then exit 1; fi
done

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
grep -Fq 'certificate  two_top.u_child.p_one  VERIFIED SAFE  haggis' out
grep -Fq 'certificate  two_top.u_child.p_two  VERIFIED SAFE  crisp-out/test/cert/' out
grep -Fq '1 task, 2 proved' out
[[ ! -e crisp-out/test/cert/two_top.u_child.p_one ]]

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
grep -Fq 'haggis: undriven const is unsupported' out
sed -i 's/haggis only/haggis on/' test.salt
run 0 constant
grep -Fq 'undriven_temporal.p_stable  proved' out
echo 'Haggis v2 cases passed.'
