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
import json, os, shutil, socket, sys, time
from pathlib import Path

case = os.environ["CASE"]
root = Path(os.environ["CRISP_ROOT"])
_, command, flag, path, output, directory = sys.argv
assert (command, flag, output) == ("synthesize", "--request", "--out")
request, out = Path(path), Path(directory)
scratch = request.parent
assert scratch.is_absolute() and request.name == "haggis-request.json" and out == scratch / "haggis-out"
r = json.loads(request.read_text())
if "positive_traces" in r["search"]:
    positive = r["search"].pop("positive_traces")
    traces = positive["vcds"]
    assert traces and all(Path(v).is_absolute() and Path(v).stat().st_size for v in traces)
    assert positive["prefix"] == "crisp_sim_tb.dut."
    if "reset" in positive:
        assert positive["reset"] == dict(signal="rst", active_low=False)
assert r.keys() == {"version", "problem", "search"} and type(r["version"]) is int and r["version"] == 3
problem, search = r["problem"], r["search"]
assert problem.keys() == {"design", "properties"}
fixture, top, labels = {
    "prefix": ("prefix", "prefix", ["limit"]),
    "wrapper": ("wrapper", "top_spec", ["p"]),
    "hint": ("wrapper", "top_spec", ["p"]),
    "local": ("resident", "resident_top", ["p_three"]),
    "bug": ("resident", "resident_top", ["p_three"]),
    "blame": ("resident", "resident_top", ["p_three"]),
    "unknown": ("spurious", "even_top", ["p_even"]),
    "unlowered": ("clocks", "two_clocks", ["p_a", "p_b"]),
    "constant": ("constant", "undriven_temporal", ["p_stable"]),
    "gap": ("gap-unchecked", "main", ["other"]),
    "missing": ("two", "two_top", ["p_one", "p_two"]),
    "partial": ("two", "two_top", ["p_one", "p_two"]),
    "controls": ("controls", "two_top", ["p_one", "p_two"]),
    "fallback": ("controls", "two_top", ["p_one", "p_two"]),
    "multiple": ("two", "two_top", ["p_one", "p_two"]),
    "escaped-plan": ("escaped", "esc_top", [r"\gen[0].m .\u.dst .p", "p_top"]),
    "escaped-bad-cut": ("escaped", "esc_top", [r"\gen[0].m .\u.dst .p", "p_top"]),
}.get(case, ("handshake", "handshake_top", ["same_word"]))
handshake = fixture == "handshake"
source = Path.cwd() / "handshake.sv" if handshake else root / f"tests/cases/veval-{fixture}.sv"
if fixture in ("wrapper", "controls", "prefix", "escaped"): source = Path.cwd() / f"{fixture}.sv"
if case == "constant": source = root / "tests/cases/undriven-temporal.sv"
if case == "gap": source = root / "tests/cases/gap-unchecked.sv"
if case in ("retry", "retry-assume"):
    source, top, labels, handshake = Path.cwd() / "retry.sv", "main", ["other"], False
assert problem["design"] == dict(top=top, files=[str(source)],
    includes=[str(root / "tests/cases")] if handshake else [], defines=["CHECK", "WIDTH=4"] if handshake else [],
    clock="clk" if handshake else None, reset=dict(signal="rst", active_low=False) if handshake else None, relaxed=True), r
seconds = search["timeout_seconds"]
assert type(seconds) is int and 1 <= seconds <= 30
tools = search["tools"]
sock = Path(search["checker_socket"])
assert sock.is_socket() and sock.absolute() == scratch / "haggis-checker.sock"
assert search == dict(timeout_seconds=seconds, jobs=4, max_depth=4, max_rounds=16,
                      tools=tools, checker_socket=str(sock), workdir=str(scratch / "haggis-work"))
assert Path(tools["crisp"]) == root / "build/crisp"
assert Path(tools["ebmc"]).is_absolute() and os.access(tools["ebmc"], os.X_OK)
assert tools["verilator"] == shutil.which("verilator")
assert tools.keys() == {"crisp", "ebmc", "verilator"}
properties = problem["properties"]
assert len(properties) == len(labels), r
for t, label in zip(properties, labels):
    if case == "prefix":
        assert t["name"] == "prefix.limit", t
        continue
    if fixture == "wrapper":
        cex = t["hint"]["cex"]
        if case == "wrapper":
            assert cex["scope"] == "dst_spec" and "$enddefinitions" in Path(cex["vcd"]).read_text(), t
        else:
            assert cex is None
        assert t == dict(name="top_spec.p", hint=dict(instance=r"u_dut.\u.dst", cex=cex)), t
        continue
    if case in ("gap", "retry", "retry-assume"):
        assert t["name"] == "main.other", t
        continue
    if fixture == "escaped":
        assert t["name"] == f"esc_top.{label}", t
        continue
    if case in ("unlowered", "constant"):
        assert t == dict(name=f"{top}.{label}", hint=None), t
        continue
    child = "u_consumer" if handshake else "u_child"
    cex = None
    if case == "local":
        vcd = Path(t["hint"]["cex"]["vcd"])
        assert vcd.parent.parent == scratch / "veval" and vcd.name == "0.vcd" and "$enddefinitions" in vcd.read_text()
        cex = dict(vcd=str(vcd), scope="resident_child_spec")
    assert t == dict(name=f"{top}.{child}.{label}", hint=dict(instance=f"{top}.{child}", cex=cex)), t

if case in ("socket", "socket-bit", "prefix", "pool"):
    assert 18 <= seconds <= 21
    replies = []
    hot = os.environ["CRISP_RESIDENT"] == "on"
    base = None
    number = 0
    def query(expected, *, dump=False, **options):
        global base, number
        before = set(Path("dumps").glob("*.txt"))
        req = dict(goal=properties[0]["name"], cuts=[], assumes_sv=None, mode="kind",
                   depth=2, timeout_seconds=15, vcd_out=None)
        req.update(options)
        with socket.socket(socket.AF_UNIX) as client:
            client.settimeout(10)
            client.connect(str(sock))
            client.sendall((json.dumps(req) + "\n").encode())
            response = json.loads(client.makefile().readline())
        assert response.keys() == {"status", "detail", "vcd"} and response["status"] == expected, (req, response)
        assert isinstance(response["detail"], str)
        assert response["vcd"] == (req["vcd_out"] if expected == "refuted" else None)
        if response["vcd"]: assert "$enddefinitions" in Path(response["vcd"]).read_text()
        if dump:
            [added] = set(Path("dumps").glob("*.txt")) - before
            flags = added.read_text().splitlines()[0].split()
            assert flags[0] == "options:" and {"--coi-seed", "--finite-prefix"} <= set(flags), flags
            if req["mode"] == "kind":
                assert "--k-induction" in flags and "--aig" not in flags, flags
            else:
                assert "--new-ic3" in flags and "--yices" not in flags, flags
        if hot and dump:
            pid, counter = added.stem.split("-")
            if base is None: base = pid
            assert pid == base and int(counter) == number, (req, added, base, number)
        if hot and (not req["assumes_sv"] or req.get("inject")):
            number += 1
        replies.append(json.dumps(response, sort_keys=True).replace(str(scratch), "<scratch>"))
        return response["detail"]

if case == "pool":
    # Count distinct engine processes, even when one check spawns several solvers.
    parents = Path("pool-parents")
    parents.touch()
    for _ in range(8):
        before = parents.stat().st_size
        query("proved")
        assert parents.stat().st_size > before
    assert len(set(parents.read_text().split())) <= search["jobs"]

    # Occupy all slots concurrently, then disconnect before the deadlines.
    parents.write_text("")
    Path("stall-solver").touch()
    clients = []
    req = dict(goal=properties[0]["name"], cuts=[], assumes_sv=None, mode="kind",
               depth=2, timeout_seconds=15, vcd_out=None)
    for _ in range(search["jobs"]):
        client = socket.socket(socket.AF_UNIX)
        client.connect(str(sock))
        client.sendall((json.dumps(req) + "\n").encode())
        clients.append(client)
    until = time.monotonic() + 4
    while len(set(parents.read_text().split())) < len(clients):
        assert time.monotonic() < until, parents.read_text()
        time.sleep(.01)
    Path("stall-solver").unlink()
    for client in clients:
        client.close()
    query("proved")
    Path("stall-solver").touch()
    assert query("unknown", timeout_seconds=1) == "checker timeout"
    Path("stall-solver").unlink()
    # A failed process must be replaced, with this request retried in isolation.
    Path("kill-once").touch()
    query("proved")
    assert not Path("kill-once").exists()
    query("refuted", cuts=["u_consumer.valid"], vcd_out=str(scratch / "retry.vcd"))
    query("proved", mode="pdr", depth=None)
    query("proved")
    parents.unlink()

if case == "prefix":
    for mode, depth in (("kind", 2), ("pdr", None)):
        wave = scratch / f"{mode}.vcd"
        query("refuted", mode=mode, depth=depth, vcd_out=str(wave), dump=True)
        header, values = wave.read_text().split("$enddefinitions $end")
        [counter] = [line.split()[3] for line in header.splitlines() if " count " in line]
        assert f"b10 {counter}" in values.splitlines(), values

    wave = scratch / "cex.vcd"
    query("refuted", mode="pdr", depth=None, cuts=["u.cut"], vcd_out=str(wave), dump=True)
    header, changes = wave.read_text().split("$enddefinitions $end")
    scope, names, values = [], {}, {}
    for line in header.splitlines():
        fields = line.split()
        if not fields: continue
        if fields[0] == "$scope":
            assert len(fields) == 4 and fields[-1] == "$end", line
            scope.append(fields[2])
        elif fields[0] == "$upscope":
            scope.pop()
        elif fields[0] == "$var":
            _, _, width, code, name, *suffix = fields
            assert suffix == (["$end"] if width == "1" else ["[1:0]", "$end"]), line
            assert code not in names and all("!" <= c <= "~" for c in code), line
            names[code] = ".".join(scope + [name])
    assert not scope
    for line in changes.splitlines():
        if not line or line.startswith("#"): continue
        bits, code = line[1:].split() if line.startswith("b") else (line[0], line[1:])
        values[names[code]] = bits
    assert len(names) == len(values), names
    for name in ("u.cut", "u.feedback", r"u.\gen[0].u.sig"):
        assert values["prefix." + name] == "1", values
    assert values["prefix.rst"] == "0" and values["prefix.count"] == "10", values
    Path(os.environ["CRISP_RESIDENT"]).write_text("\n".join(replies))
if case in ("socket", "socket-bit"):
    cuts = ["u_consumer.valid", "u_consumer.data"]
    query("proved", dump=True)
    query("refuted", cuts=cuts, depth=5, vcd_out=str(scratch / "trace.vcd"), dump=True)
    query("refuted", cuts=cuts[:1], dump=True)
    query("proved", inject=None, dump=True)
    if case == "socket":  # Only the word-level task uses Yices.
        Path("stall-solver").touch()
        assert query("unknown", timeout_seconds=1, dump=True) == "checker timeout"
        Path("stall-solver").unlink()
    query("proved", dump=True)
    assert "missing" in query("unsupported", cuts=["u_consumer.missing"])
    query("proved", dump=True)
    query("unknown", goal="handshake_top.limit")
    # The task's reset disables the first attempt, which would read X one tick back.
    query("proved", goal="handshake_top.held", dump=True)
    def sampled(module, disable):
        return [dict(module=module, item=f"assume property (@(posedge clk) {disable} $stable(data));")]
    mutant = "mutant: assert property (@(posedge clk) disable iff (rst) data == $past(data));"
    query("refuted", goal="handshake_top.mutant", inject=[dict(module=top, item=mutant)], dump=True)
    query("proved", inject=sampled(top, "disable iff (rst)"), dump=True)
    for disable in ("disable iff (!rst)", ""):
        assert "non-two-state sample" in query("unsupported", inject=sampled(top, disable))
    # An injected child assumption protects its port only for this request.
    masked = sampled("consumer", "disable iff (rst)")
    query("proved", inject=masked, cuts=["u_consumer.data"])
    assert "protected" in query("unsupported", inject=masked, cuts=["u_consumer.rst"])
    query("refuted", cuts=["*.rst"])
    query("refuted", cuts=cuts, depth=8)
    query("refuted", cuts=cuts, mode="pdr", depth=None, dump=True)
    monitor = scratch / "monitor.sv"
    monitor.write_text("""module constrain(input clk);
    assume property (@(posedge clk) !handshake_top.u_consumer.valid);
endmodule
bind handshake_top constrain restrict_valid(clk);
""")
    inject = [dict(module=top, item="assume property (@(posedge clk) !u_consumer.valid);")]
    query("proved", cuts=cuts, inject=inject, dump=True)
    query("proved", cuts=cuts, inject=inject, assumes_sv=str(monitor), dump=True)
    invalid = [dict(module=top, item="invalid")]
    query("unsupported", cuts=cuts, inject=invalid)
    query("proved", cuts=cuts, assumes_sv=str(monitor), inject=invalid)
    query("refuted", cuts=cuts, dump=True)
    query("proved", cuts=cuts, assumes_sv=str(monitor))
    query("proved", cuts=cuts, assumes_sv=str(monitor), depth=8)
    # Monitor state comes with its assumption, and decides as the bound monitor does.
    state = ("reg stalled = 0; reg [3:0] last;\n"
             "always @(posedge clk) begin stalled <= {0}valid && !ready; last <= {0}data; end\n")
    keep = "keep: assume property (@(posedge clk) rst || !stalled || ({0}valid && {0}data == last));"
    history = scratch / "history.sv"
    for body, expected in ((state + keep, "proved"), (state + keep.replace(" && {0}data == last", ""), "refuted")):
        history.write_text("module history(input clk, rst, ready);\n" + body.format("handshake_top.u_consumer.") +
                           "\nendmodule\nbind handshake_top history keep_word(clk, rst, ready);\n")
        stateful = [dict(module=top, item=body.format("u_consumer."))]
        for mode, depth in (("kind", 2), ("pdr", None)):
            query(expected, cuts=cuts, inject=stateful, mode=mode, depth=depth, dump=True)
            query(expected, cuts=cuts, inject=stateful, assumes_sv=str(history), mode=mode, depth=depth, dump=True)
            query(expected, cuts=cuts, assumes_sv=str(history), mode=mode, depth=depth)
    # It may drive only what it declares: the design stays as it was opened.
    declared = "assign only what it declares"
    for write, reason in (("always @(posedge clk) valid <= 0;", declared), ("assign u_consumer.data = 0;", declared),
                          ("wire w = valid; assign w = 0;", "constraint is not a definition")):
        driven = [dict(module=top, item=write + " low: assume property (@(posedge clk) !u_consumer.valid);")]
        detail = query("unsupported", cuts=cuts, inject=driven)
        assert reason in detail, detail
        query("refuted", cuts=cuts, inject=driven, assumes_sv=str(history))
    query("refuted", cuts=cuts, dump=True)
    monitor.write_text(monitor.read_text().replace("!handshake_top.u_consumer.valid", "1'b1"))
    query("refuted", cuts=cuts, depth=5, assumes_sv=str(monitor))
    query("proved", dump=True)
    assert "absent" in query("unsupported", goal="handshake_top.absent")
    monitor.write_text("module broken(;")
    assert query("unsupported", assumes_sv=str(monitor))
    query("proved", dump=True)
    for bad in (1, [1], [{}], [dict(module="", item="a")], [dict(module=top, item=1)]):
        query("unsupported", inject=bad)
    Path(os.environ["CRISP_RESIDENT"]).write_text("\n".join(replies))
if case == "stall":
    time.sleep(20)
if case == "budget":
    assert 1 <= seconds <= 2, seconds
    time.sleep(seconds + 0.05)
out.mkdir(exist_ok=True)
(out / "diagnostics.json").write_bytes(b'{ "extra": [ 1, 2 ] }\n')
outcomes = []
for t in properties:
    name = t["name"]
    target = dict(name="target", goal=name, mode="kind", depth=2, cuts=[], uses=[])
    plan = dict(kind="plan", goal=name, contract_sv=None, obligations=[target])
    outcomes.append(dict(property=name, outcome=plan))
result = dict(version=3, outcomes=outcomes)
goal = outcomes[0]
if case in ("prefix", "wrapper", "hint", "unknown", "local", "bug", "constant", "gap", "unlowered", "partial", "fallback", "reason", "wrong-zero"):
    for entry in (outcomes[1:] if case in ("partial", "fallback") else outcomes):
        entry["outcome"] = dict(kind="unknown", reason="" if case == "reason" else "no contract")
elif case == "retry-assume":
    plan["contract_sv"] = "extra.sv"
    (out / "extra.sv").write_text("""module extra(input clk, x);
    added: assume property (@(posedge clk) x);
endmodule
bind main extra monitor(clk, x);
""")
elif case == "multiple":
    target.update(mode="pdr", depth=None)
    del plan["contract_sv"]
elif case == "escaped-plan":
    outcomes[0]["outcome"]["obligations"][0]["cuts"] = [r"\gen[0].m .\u.dst .x"]
    outcomes[1]["outcome"]["obligations"][0]["cuts"] = ["z"]
elif case == "escaped-bad-cut":
    outcomes[0]["outcome"]["obligations"][0]["cuts"] = [r"\gen[0].m .\u.dst .x extra"]
elif case == "missing":
    outcomes.pop()
elif handshake and case != "null":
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
    if case in ("proved", "refuted"): plan["kind"] = case
    if case == "mismatch": plan["goal"] = lemma["goal"]
    if case == "empty": plan["obligations"] = []
    if case == "duplicate-name": target["name"] = "c0"
    if case == "forward": lemma["uses"] = ["target"]
    if case == "cycle": target["uses"] = ["target"]
    if case == "mode": target["mode"] = "bmc"
    if case == "depth": target["depth"] = 0
    if case == "no-depth": del target["depth"]
    if case == "fraction": target["depth"] = 1.5
    if case == "pdr-depth": target["mode"] = "pdr"
    if case == "empty-goal": target["goal"] = ""
    if case == "bad-uses": target["uses"] = "c0"
    if case == "empty-path": plan["contract_sv"] = ""
    if case == "cuts": target["cuts"] = [1]
    if case == "bad-cut": target["cuts"] = ["u_consumer.missing"]
    if case == "escape": plan["contract_sv"] = "../escape"
    if case == "absolute": plan["contract_sv"] = str(path)
    if case == "absent": path.unlink()
    if case == "symlink":
        path.unlink()
        path.symlink_to(request)
if case == "escape": (out.parent / "escape").write_text("outside")
if case == "unexpected": outcomes.append(dict(goal, property="other"))
if case == "no-property": del goal["property"]
if case == "duplicate": outcomes.append(goal)
if case == "null": (out / "diagnostics.json").write_bytes(b"opaque")
if case == "version": result["version"] = "3"
if case == "float-version": result["version"] = 3.0
if case == "no-outcomes": del result["outcomes"]
if case == "empty-outcomes": outcomes.clear()
(out / "result.json").write_text(json.dumps(result))
if case.startswith("exit-"):
    print("  unvalidated  proved  ")
    sys.exit(int(case.split("-")[1]))
if case == "wrong-zero": sys.exit(0)
sys.exit(2 if any(e["outcome"]["kind"] == "unknown" for e in outcomes) else 0)
PY
chmod +x haggis

run() {
    local expected=$1 status=0
    PATH="${3:-$PATH}" CASE=$2 "$root/build/crisp" test.salt >out 2>err || status=$?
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
# The assertion fails at cycle 2, but the assumption rules out cycle 3.
cat >prefix.sv <<'EOF'
module tap(input sig, output seen);
    assign seen = sig;
endmodule
module probe(input rst, cut, output fail);
    // The undriven bit needs a private input during netlist conversion.
    wire free_bit, feedback;
    tap \gen[0].u (free_bit, feedback);
    assign fail = !rst && cut && feedback;
endmodule
module prefix(input clk, rst, enable);
    wire fail;
    probe u(rst, enable, fail);
    reg [1:0] count = 0;
    always @(posedge clk) count <= count + 1;
    assume property (@(posedge clk) count < 3);
    limit: assert property (@(posedge clk) count < 2 || !fail);
endmodule
EOF
mkdir dumps
for mode in kind pdr; do
    cat >test.salt <<EOF
[resource]
thread 8
timeout 30
[files]
prefix.sv
[design]
top prefix
[options]
mode $mode
EOF
    if [[ $mode == kind ]]; then echo 'depth 2' >>test.salt; fi
    run 3 prefix
    grep -q 'prefix[.]limit  unknown.*no-witness-loop' out
done
echo 'haggis only' >>test.salt
for resident in on off; do
    CRISP_RESIDENT=$resident CRISP_DUMP_DIR=$PWD/dumps run 3 prefix
    grep -Fq 'haggis: no contract' out
done
diff -u on off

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
grep -Fq 'haggis: no contract' out
echo 'properties resident_top.u_child.p_bound' >>test.salt
CRISP_HAGGIS="$work/missing" run 0 decided
[[ ! -e $dest ]]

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
mkdir no-verilator
ln -s "$(command -v python3)" "$(command -v ltl2tgba)" no-verilator/
ln -s /bin/false no-verilator/ebmc
run 0 null "$PWD/no-verilator"
grep -Fq "$name  proved" out
grep -Fq "haggis: composed from obligation target" out
cmp "$dest/diagnostics.json" <(printf opaque)
cp handshake.sv base.sv
sed -i '/consumer u_consumer/a\    reg [5:0] c = 0; always @(posedge clk) if (c != 0) c <= c + 1;\n    limit: assert property (@(posedge clk) c < 30);\n    held: assert property (@(posedge clk) disable iff (rst) !$past(valid) || $past(ready) || data == $past(data));' handshake.sv
cp test.salt base.salt
printf 'level word\nproperties %s\n' "$name" >>test.salt
mkdir solver
cat >solver/yices-smt2 <<EOF
#!/bin/sh
if test -f "$PWD/pool-parents"; then echo "\$PPID" >> "$PWD/pool-parents"; fi
if test -f "$PWD/kill-once"; then rm "$PWD/kill-once"; kill -KILL "\$PPID"; exec sleep 30; fi
if test -f "$PWD/stall-solver"; then exec sleep 30; fi
exec "$(command -v yices-smt2)" "\$@"
EOF
chmod +x solver/yices-smt2
(unset CRISP_DUMP_DIR; CRISP_LAZY_ELAB=1 CRISP_RESIDENT=on run 0 pool "$PWD/solver:$PATH")
for scenario in socket socket-bit; do
    if [[ $scenario == socket-bit ]]; then
        sed -i 's/^mode kind$/mode pdr/; /^depth /d; s/^level word$/level bit/' test.salt
    fi
    CRISP_RESIDENT=on CRISP_DUMP_DIR=$PWD/dumps run 0 "$scenario" "$PWD/solver:$PATH"
    CRISP_RESIDENT=off CRISP_DUMP_DIR=$PWD/dumps run 0 "$scenario" "$PWD/solver:$PATH"
    diff -u on off
done
mv base.salt test.salt
mv base.sv handshake.sv
# A stalled local solver must yield before the search, which uses
# its entire allowance and publishes after expiry. Composition still has time.
mkdir slow
printf '#!/bin/sh\nexec sleep 30\n' >slow/yices-smt2
chmod +x slow/yices-smt2
cp test.salt base.salt
sed -i 's/timeout 30/timeout 9/' test.salt
printf 'level word\nveval on\n' >>test.salt
run 0 budget "$PWD/slow:$PATH"
grep -Fq 'veval phase timeout' "$(sed -n 's/^  progress  //p' out)"
grep -Fq "$name  proved" out
sed 's/timeout 30/timeout 4/; s/haggis only/haggis on/' base.salt >test.salt
run 0 stall
grep -Fq 'haggis: search timeout' "$(sed -n 's/^  progress  //p' out)"
grep -Fq "$name  proved" out
mv base.salt test.salt

# Immediate and anonymous checks stay with the whole-design engine.
cp handshake.sv base.sv
sed -i '/consumer u_consumer/a\    always @(posedge clk) begin assert (!push); named: assert (ready); end\n    assert property (@(posedge clk) !push);' handshake.sv
sed -i 's/haggis only/haggis on/' test.salt
run 1 plain
grep -Fq '1 task, 1 proved, 0 passed, 3 refuted' out
sed -i 's/haggis on/haggis only/' test.salt
sed -i '/same_word: assert/,/past(data)/d' handshake.sv
CRISP_HAGGIS="$work/missing" run 3 skipped
grep -Fq '3 unknown' out
mv base.sv handshake.sv
run 0 plain
cmp "$dest/diagnostics.json" <(printf '%s\n' '{ "extra": [ 1, 2 ] }')
grep -Fq "$name  proved" out
grep -Fq 'target uses c0' "$report"
grep -Fq 'without `c0`' "$report"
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
for bad in bogus assume bad-cut; do
    run 3 "$bad"
    grep -Fq "$name  unknown" out
    grep -Fq 'haggis: plan did not compose' out
    if grep -Fq 'VERIFIED SAFE' out; then exit 1; fi
    if [[ $bad == assume ]]; then grep -Fq 'contract changed the design assumptions' out; fi
done
for bad in mismatch empty duplicate-name forward cycle mode depth no-depth fraction pdr-depth cuts bad-uses empty-goal \
           escape absolute symlink absent empty-path proved refuted unexpected no-property duplicate \
           version float-version no-outcomes empty-outcomes reason wrong-zero exit-1 exit-2 exit-3; do
    run 2 "$bad"
    case $bad in
        mismatch) grep -Fq 'plan.goal does not match property' err ;;
        escape|absolute|symlink|absent|empty-path) grep -Fq 'invalid Haggis contract_sv' err ;;
        proved|refuted) grep -Fq 'invalid Haggis outcome' err ;;
        unexpected|no-property|duplicate) grep -Fq 'unexpected Haggis property' err ;;
        *version|*outcomes) grep -Fq 'invalid Haggis v3 result.json' err ;;
        reason) grep -Fq 'missing Haggis reason' err ;;
        exit-2|wrong-zero) grep -Fq 'exit code disagrees' err ;;
        exit-*) grep -Fq "Haggis failed (exit ${bad#exit-})" err ;;
    esac
    if grep -Eq 'VERIFIED SAFE|  proved  ' out; then exit 1; fi
done

salt resident resident_top <<'EOF'
[options]
properties resident_top.u_child.p_three
certify on
haggis only
EOF
run 3 bug
grep -Fq 'resident_top.u_child.p_three  unknown' out
grep -Fq 'haggis: no contract' out
sed -i 's/haggis only/haggis on/' test.salt
run 1 bug
grep -Fq 'resident_top.u_child.p_three  refuted' out
echo 'undriven const' >>test.salt
run 1 bug
grep -Fq 'resident_top.u_child.p_three  refuted' out
sed -i 's/haggis on/haggis only/' test.salt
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

# Lowering fails on two sampling clocks. Both unknown goals must still reach EBMC.
salt clocks two_clocks <<'EOF'
[options]
frontend native
haggis on
EOF
run 0 unlowered
grep -Fq '1 task, 2 proved' out

# An unknown goal needs a whole-design certificate. The plugin proof must be counted exactly once.
salt two two_top <<'EOF'
[options]
mode kind
depth 5
properties two_top.u_child.*
certify on
haggis on
EOF
run 2 missing
grep -Fq 'missing Haggis outcome for two_top.u_child.p_two' err
run 0 partial
grep -Fq "certificate  two_top.u_child.p_one  VERIFIED SAFE  $dest/compose-0/cert/" out
grep -Fq 'certificate  two_top.u_child.p_two  VERIFIED SAFE  crisp-out/test/cert/' out
grep -Fq '1 task, 2 proved' out
[[ ! -e crisp-out/test/cert/two_top.u_child.p_one ]]
run 0 multiple
grep -Fq '1 task, 2 proved' out
[[ -s $dest/compose-0/cert/two_top.u_child.p_one/manifest.json ]]
[[ -s $dest/compose-1/cert/two_top.u_child.p_two/manifest.json ]]

# A temporal assumption runs Spot in both the trigger probe and its uncut retry.
# Stall those calls for the first plan only, leaving the proof workers alone.
cat >controls.sv <<'EOF'
module two_child(input clk, input [1:0] x);
    p_one: assert property (@(posedge clk) x[0] |=> x[0]);
    p_two: assert property (@(posedge clk) x[1] |=> x[1]);
endmodule
module two_top(input clk, input [1:0] a);
    high: assume property (@(posedge clk) a[1]);
    hold: assume property (@(posedge clk) a[0] |=> a[0]);
    two_child u_child(clk, a);
endmodule
EOF
cat >test.salt <<'EOF'
[resource]
thread 8
timeout 4
[files]
controls.sv
[design]
top two_top
[options]
frontend native
mode kind
depth 5
haggis only
EOF
mkdir slow-spot
cat >slow-spot/ltl2tgba <<'EOF'
#!/bin/sh
case "$PWD" in
    */compose.*/obligation[12]/*)
        plan=${PWD%/obligation*}
        test -f "$STALL" || echo "$plan" >"$STALL"
        if test "$plan" = "$(cat "$STALL")"; then exec sleep 30; fi ;;
esac
exec "$SPOT" "$@"
EOF
chmod +x slow-spot/ltl2tgba
run 0 controls
for i in 0 1; do
    grep -Fq 'goal vacuity on the uncut chip (Spec 21): triggered' "$dest/compose-$i/compose-report.md"
done
for scenario in controls fallback; do
    if [[ $scenario == fallback ]]; then sed -i 's/haggis only/haggis on/' test.salt; fi
    STALL=$PWD/$scenario.stalled SPOT=$(command -v ltl2tgba) run 0 "$scenario" "$PWD/slow-spot:$PATH"
    [[ -s $scenario.stalled ]]
    grep -Fq '1 task, 2 proved' out
    grep -Fq 'goal vacuity on the uncut chip (Spec 21): unchecked' "$report"
    progress=$(sed -n 's/^  progress  //p' out)
    [[ $(grep -c '^final' "$progress") == 2 ]]
    grep -Eq '^final.*p_one.*proved.*unchecked$' "$progress"
    grep -Eq '^final.*p_two.*proved.*triggered$' "$progress"
    if [[ $scenario == controls ]]; then
        awk '/^haggis.*p_two.*proved/ {ready=1} /^control/ {exit !ready}' "$progress"
        grep -Fq 'goal vacuity on the uncut chip (Spec 21): triggered' "$dest/compose-1/compose-report.md"
    else
        grep -Eq '^haggis.*p_two.*unknown' "$progress"
        awk '/^final.*p_two.*proved/ {ready=1} /^control/ {exit !ready}' "$progress"
    fi
done

salt two two_top <<'EOF'
[options]
mode compose
goal two_top.u_child.p_one
haggis on
EOF
run 2 compose
grep -Fq 'mode compose requires haggis off' err

# Whole-design fallback respects constant undriven nets.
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
grep -Fq 'haggis: no contract' out
sed -i 's/haggis only/haggis on/' test.salt
run 0 constant
grep -Fq 'undriven_temporal.p_stable  proved' out
cat >wrapper.sv <<'EOF'
module dst(input clk, x, output reg q);
    initial q = 0;
    always @(posedge clk) q <= x;
endmodule
module dut(input clk, x);
    wire q;
    dst \u.dst (clk, x, q);
endmodule
module top_spec(input clk, x);
    dut u_dut(clk, x);
    p: assert property (@(posedge clk) !u_dut.\u.dst .q);
endmodule
EOF
cat >test.salt <<'EOF'
[resource]
thread 8
timeout 30
[files]
wrapper.sv
[design]
top top_spec
[options]
mode kind
depth 2
haggis only
EOF
run 3 hint
echo 'veval on' >>test.salt
run 3 wrapper

# The source file must stay for the DUT. Both the usual wrapper name and
# its first alternative are already declared, even outside the hierarchy.
cat >wrapper.sv <<'EOF'
module top_spec_(); endmodule
module top(input clk, x, output reg q);
    always @(posedge clk) q <= x;
endmodule
module top_spec(input clk, x);
    wire q;
    top u_dut(clk, x, q);
    p: assert property (@(posedge clk) x |=> q);
endmodule
EOF
sed -i 's/veval on/veval only/; /haggis only/d' test.salt
run 0 decided
grep -Fq 'proved in top_spec.u_dut (veval)' out
if grep -Fq 'duplicate definition' err; then exit 1; fi

# Discovery keeps the gap in the inventory. Checking it still retries native.
for mode in pdr bmc; do
    cat >test.salt <<EOF
[resource]
timeout 30
[files]
$root/tests/cases/gap-unchecked.sv
[design]
top main
[options]
mode $mode
properties main.other
haggis on
EOF
    if [[ $mode == bmc ]]; then echo 'depth 4' >>test.salt; fi
    mkdir "gap-$mode"
    CRISP_DUMP_DIR=$PWD/gap-$mode run 1 gap "$PWD/no-verilator"
    grep -Fxq 'main.other: UNSUPPORTED: call in disable iff' "gap-$mode"/*
    grep -Fq 'using --frontend ebmc' "gap-$mode"/*
    grep -Fq 'main.other  refuted' out
done
# A reset identity function leaves the temporal assumption unchanged.
# A contract adding another assumption must still fail the ledger check.
cat >retry.sv <<'EOF'
module main(input logic clk, rst, x, input logic [1:0] sel);
    logic d;
    always_comb casez (sel)
        2'b1?: d = 1;
        default: d = 0;
    endcase
    function automatic logic mask(input logic v); mask = v; endfunction
    hold: assume property (@(posedge clk) disable iff (rst) x |=> x);
    other: assert property (@(posedge clk) disable iff (mask(rst)) x |=> x);
endmodule
EOF
cat >test.salt <<'EOF'
[resource]
timeout 30
[files]
retry.sv
[design]
top main
[options]
mode kind
depth 2
haggis only
EOF
run 0 retry "$PWD/no-verilator"
grep -Fq 'haggis: composed from obligation target' out
grep -Fq 'design-internal assumption: `main.hold`' "$report"
run 3 retry-assume "$PWD/no-verilator"
grep -Fq 'contract changed the design assumptions' out

# Escaped hierarchical identifiers in Haggis plans, SALT replays and compose for-patterns.
cat >escaped.sv <<'EOF'
module leaf(input clk, input x, output wire y);
    assign y = x;
    p: assert property (@(posedge clk) y == x);
endmodule
module mid(input clk, input x);
    wire y;
    leaf \u.dst (clk, x, y);
endmodule
module esc_top(input clk, input x);
    wire z = x;
    mid \gen[0].m (clk, z);
    p_top: assert property (@(posedge clk) \gen[0].m .\u.dst .y == \gen[0].m .\u.dst .x);
endmodule
EOF
cat >test.salt <<'EOF'
[resource]
timeout 30
[files]
escaped.sv
[design]
top esc_top
[options]
mode kind
depth 2
haggis only
EOF
run 0 escaped-plan "$PWD/no-verilator"
grep -Fq 'esc_top.\gen[0].m .\u.dst .p  proved' out
grep -Fq 'esc_top.p_top  proved' out
grep -Fq -- "--cutpoint '\\gen[0].m .\\u.dst .x'" crisp-out/test/haggis/compose-0/compose-report.md
(cd crisp-out/test/haggis && "$root/build/crisp" plans/0/proof.salt >replay0.out 2>replay0.err)
grep -Fq 'esc_top.\gen[0].m .\u.dst .p  proved' crisp-out/test/haggis/replay0.out
(cd crisp-out/test/haggis && "$root/build/crisp" plans/1/proof.salt >replay1.out 2>replay1.err)
grep -Fq 'esc_top.p_top  proved' crisp-out/test/haggis/replay1.out
CRISP_LAZY_ELAB=1 CRISP_COI_LAZY_ASSUMPTIONS=contained run 0 escaped-plan "$PWD/no-verilator"
grep -Fq -- "--cutpoint '\\gen[0].m .\\u.dst .x'" "$dest/compose-0/compose-report.md"
grep -Fq -- '--cutpoint z' "$dest/compose-1/compose-report.md"
digest=$(python3 -c 'import hashlib; print(hashlib.sha256(open("escaped.sv", "rb").read()).hexdigest())')
for i in 0 1; do
    grep -Fq "$digest" "$dest/compose-$i/compose-report.md"
done
awk '/^obligation/ {n++} /^control/ && n < 2 {exit 1} END {if(n != 2) exit 1}' "$(sed -n 's/^  progress  //p' out)"
if grep -Fq -- "--cutpoint '\\gen[0].m .\\u.dst .x'" "$dest/compose-1/compose-report.md"; then exit 1; fi
run 2 escaped-bad-cut "$PWD/no-verilator"
grep -Fq 'expected a single nonempty SALT token' err

cat >compose-escaped.salt <<'EOF'
[resource]
timeout 30
[files]
escaped.sv
[design]
top esc_top
[options]
mode compose
goal esc_top.\gen[0].m .\u.dst .p
[obligation leaf_ok]
mode kind
depth 2
for \gen[0].m .\u.dst
cut x
property p
EOF
"$root/build/crisp" compose-escaped.salt >out 2>err
grep -Fq 'esc_top.\gen[0].m .\u.dst .p  proved' out
echo 'Haggis v3 cases passed.'
