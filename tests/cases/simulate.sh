#!/usr/bin/env bash
set -Eeuo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-$root/build}/crisp-sim.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$work"
trap 'cat out err >&2' ERR
run() {
    local status=0
    "$root/build/crisp" test.salt >out 2>err || status=$?
    [[ $status == "$1" ]]
}

cat >test.salt <<'EOF'
[files]
sample.sv
[design]
top sample
param MAX 7
[options]
mode simulate
depth 64
properties sample.good*
EOF
cat >sample.sv <<'EOF'
typedef enum logic [1:0] { IDLE, SEND } op_t;
module sample #(parameter MAX=3)(input clk, rst_n, hold, input [23:0] data, code, input op_t op);
    default clocking cb @(posedge clk); endclocking
    assume property (disable iff (!rst_n) data <= MAX);
    assume property (op == SEND);
    assume property (code inside {2,4,[7:9]});
    assume property (disable iff (!rst_n) hold |=> $stable(data));
    logic [1:0] pipe;
    always_ff @(posedge clk) pipe <= {pipe[0], hold};
    good_delay: assert property (disable iff (!rst_n) hold |-> ##2 pipe[1]);
    later: assume property (hold |-> ##[1:2] !hold);
    good_width: assert property (hold |-> ##[1:2] !hold);
    good_bounds: assert property (op == SEND && data <= 7 && code inside {2,4,[7:9]});
    good_hold: assert property (disable iff (!rst_n) hold |=> data == $past(data));
    good_change: assert property (($rose(hold) || $fell(hold)) |-> $changed(hold));
    good_idle: assert property (data > 7 |-> 0);
    bad: assert property (0);
endmodule
EOF
run 0
grep -Fq 'inferred_reset rst_n low' out
[[ ! -s err ]]
[[ $(grep -c 'passed .*8x64 legal cycles' out) == 6 ]]
grep -q 'good_delay .* triggered' out
grep -q 'good_hold .* triggered' out
grep -q 'good_idle .* not triggered' out

sed -i '/^param /d; /^properties /d' test.salt
cat >sample.sv <<'EOF'
module sample(input clk, x);
    later: assume property (@(posedge clk) 1 |-> ##[1:$] x);
    fails: assert property (@(posedge clk) 0);
endmodule
EOF
run 3
grep -Fq 'skipped assume sample.later: unbounded delay' err
grep -q 'sample.fails  unknown .*sample.fails.vcd .*unconfirmed.*assumptions were skipped' out
grep -Fq '$enddefinitions' crisp-out/test/sample.fails.vcd
grep -Fq $'final\tsample.fails\t\tunknown\t' "$(sed -n 's/^  progress  //p' out)"

cat >sample.sv <<'EOF'
module sample(input clk, en, input bit line, input [31:0] word);
    default clocking cb @(posedge clk); endclocking
    int n = -3;
    always_ff @(posedge clk) n <= n + 1;
    initial assume (line);
    initial assume property (word == 12345);
    always @(posedge clk) if (n > -3) begin
        if (en) assume property (word == 67890);
        else assume property (word == 42);
    end
    assume property ($changed(line) |=> $stable(line)[*2]);
    legal: assert property (word == (n == -3 ? 12345 : en ? 67890 : 42));
    pulse: assert property (n < 0 |-> line);
    cold: assert property (n < -1 |-> $past(n, 2) == -3);
    released: cover property (!line);
endmodule
EOF
run 0
[[ ! -s err ]]
[[ $(grep -c 'passed .*8x64 legal cycles  triggered' out) == 3 ]]
grep -Fq 'sample.released  covered' out

cat >sample.sv <<'EOF'
`begin_keywords "1364-2001"
module sample(input clk, bit, output reg q);
    always @(posedge clk) q <= bit;
endmodule
`end_keywords
module observer(input clk, q);
    follows: assert property (@(posedge clk) 1 |=> q == $past(sample.\bit ));
endmodule
bind sample observer obs(clk, q);
EOF
run 0
grep -q 'sample.obs.follows  passed .*8x64 legal cycles  triggered' out

cat >sample.sv <<'EOF'
typedef struct packed { logic [15:0] data; logic flag; } word_t;
module sample(input clk, input word_t words[2]);
    for (genvar j=0; j<2; j++) begin: lanes
        assume property (@(posedge clk) words[j].data == 1234);
    end
endmodule
module observer(input tick, input word_t item);
    bad: assert property (@(posedge tick) 1 |-> ##2 item.data != 1234);
    later: assert property (@(posedge tick) item.flag |-> ##[1:$] item.flag);
endmodule
bind sample observer obs(clk, words[1]);
EOF
echo 'seed 42' >>test.salt
run 1
grep -Fq 'CRISP_SIM_FAIL prop=sample.obs.bad run=0 cycle=2' out
grep -Fq 'sample.obs.bad  refuted' out
grep -Fq 'skipped assert sample.obs.later: unbounded delay' err
grep -q 'sample.obs.later  unknown .*unchecked' out
wave=crisp-out/test/sample.obs.bad.vcd
grep -Fq '$enddefinitions' "$wave"
cp "$wave" seed42.vcd
run 1
cmp seed42.vcd "$wave"
sed -i 's/^seed 42$/seed 99/' test.salt
run 1
[[ -s $wave ]]
if cmp -s seed42.vcd "$wave"; then echo "Seed 99 reproduced seed 42" >&2; exit 1; fi

cat >sample.sv <<'EOF'
module sample(input clk);
    int t = 0;
    always_ff @(posedge clk) t <= t + 1;
    wire a = t == 0;
    wire rst = t == 2;
    default clocking cb @(posedge clk); endclocking
    first_hit: assert property (a |-> ##[1:3] t == 1);
    middle_hit: assert property (a |-> ##[1:3] t == 2);
    last_hit: assert property (a |-> ##[1:3] t == 3);
    immediate_hit: assert property (a |-> ##[0:2] a);
    shifted: assert property (a |=> ##[0:2] t == 3);
    cancelled: assert property (disable iff (rst) a |-> ##[1:3] 0);
    at_deadline: assert property (disable iff (rst) a |-> ##[0:2] 0);
    hit: cover property (a |-> ##[1:3] t == 2);
    standalone: cover property (##[1:3] t == 1);
    early: cover property (a |-> ##[1:3] a);
    reset_hit: cover property (disable iff (rst) a |-> ##[1:3] t == 3);
    overlap: assert property (t <= 1 |-> ##[1:3] t == 1);
    two_steps: assert property (t <= 1 |-> ##[1:2] t == 1 ##1 t == 2);
    retry: assert property (a |-> ##[1:2] t < 3 ##1 t == 3);
    before_min: assert property (a |-> ##[1:3] a);
    after_max: assert property (a |-> ##[1:3] t == 4);
    shifted_miss: assert property (a |=> ##[0:2] a);
    too_long: assert property (a |=> ##[1:256] a);
endmodule
EOF
run 1
grep -Fq 'CRISP_SIM_FAIL prop=sample.overlap run=0 cycle=4' out
grep -Fq 'CRISP_SIM_FAIL prop=sample.two_steps run=0 cycle=3' out
for prop in retry first_hit middle_hit last_hit immediate_hit shifted cancelled at_deadline; do
    grep -q "sample.$prop  passed .* triggered$" out
done
grep -Fq 'sample.hit  covered' out
grep -Fq 'sample.standalone  covered' out
grep -Fq 'sample.early  not covered' out
grep -Fq 'sample.reset_hit  not covered' out

grep -Fq 'skipped assert sample.too_long: expected an ordered delay range within 256 cycles' err
for prop in before_min after_max shifted_miss; do
    grep -Fq "CRISP_SIM_FAIL prop=sample.$prop run=0 cycle=3" out
done

cat >sample.sv <<'EOF'
module sample(input clk);
    int n = 0;
    always_ff @(posedge clk) n <= n + 1;
    late: assert property (@(posedge clk) n != 40);
    bad_a: assert property (@(posedge clk) 0);
    bad_b: assert property (@(posedge clk) 0);
    good: assert property (@(posedge clk) 1);
endmodule
EOF
run 1
journal=$(sed -n 's/^  progress  //p' out)
for prop in sample.bad_a sample.bad_b; do
    grep -Fq "CRISP_SIM_FAIL prop=$prop run=0 cycle=0" out
    grep -Fq "$prop  refuted" out
    grep -Fq $'final\t'"$prop"$'\t\trefuted\t' "$journal"
done
grep -q 'sample.good  passed .*8x64 legal cycles' out
grep -Fq 'CRISP_SIM_FAIL prop=sample.late run=0 cycle=40' out
[[ $(grep -c 'CRISP_SIM_FAIL prop=sample.bad_a ' out) == 8 ]]
grep -Fq $'final\tsample.good\t\tpassed\t' "$journal"
a=crisp-out/test/sample.bad_a.vcd
b=crisp-out/test/sample.bad_b.vcd
[[ -s $a && -s $b && ! $a -ef $b ]]
cmp "$a" "$b"
late=crisp-out/test/sample.late.vcd
[[ ! $late -ef $a && ! $late -ef $b ]]
cmp "$a" "$late"
grep -Fxq '#81' "$late"

cat >sample.sv <<'EOF'
module sample #(parameter logic [3:0] MASK = 5)(input clk, input signed [7:0] x, input v);
    wire \sub.valid = v;
    logic signed [7:0] q1 = 0, q2 = 0;
    always_ff @(posedge clk) begin q1 <= x; q2 <= q1; end
    default clocking cb @(posedge clk); endclocking
    assume property (x inside {[-8'sd100:8'sd100]});
    bounds: assert property (x >= -100 && x <= 100);
    negative: cover property (x < 0);
    signed_range: assert property (x inside {[-8'sd100:8'sd100]});
    signed_prev: assert property (q1 < 0 |-> $past(x) < 0);
    delay: assert property (q2 == $past(x, 2));
    escaped: assert property (\sub.valid == $sampled(v));
    forms: assert property (MASK[0] && MASK[3:2] == 1 && $bits(x) == 8 && $size(x) == 8 &&
                            x[$clog2(8)-1:0] <= 7 && (&{8{v}}) == v);
    pulse: cover property (v ##1 !v);
endmodule
EOF
run 0
[[ $(grep -c 'passed .*8x64 legal cycles' out) == 6 ]]
grep -Fq 'sample.negative  covered' out
grep -Fq 'sample.pulse  covered' out

cat >sample.sv <<'EOF'
module sample(input clk, rst_n, input [3:0] cfg, strap);
    logic [3:0] mode, q;
    always_ff @(posedge clk) if (!rst_n) mode <= strap;
    always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= 5;
    default clocking cb @(posedge clk); endclocking
    default disable iff (!rst_n);
    restrict property (disable iff (0) strap == 3);
    assume property (cfg inside {[1:2]});
    assume property ($stable(cfg));
    latched: assert property (mode == 3 && strap == 3);
    history: assert property (q == 5 && $past(q) == 5 && $past(cfg) == cfg);
    carried: assert property (disable iff (0) !rst_n |=> q == 5);
    cancelled: assert property (!rst_n |=> 0);
endmodule
EOF
run 0
[[ $(grep -c 'passed .*8x64 legal cycles' out) == 4 ]]
grep -q 'sample.carried  passed .*  triggered$' out
grep -q 'sample.cancelled  passed .*not triggered' out

cat >sample.sv <<'EOF'
module sample(input clk, a);
    bit tmp;
    always @(posedge clk) begin
        tmp = a;
        if (tmp) unsafe_guard: assume property (a);
        direct: assert (!a);
        if (a) nested: assert (!a);
        tmp = 0;
    end
    always @(posedge clk) repeat (2) looped: assume property (a);
    kept: assert property (@(posedge clk) (!a) || a);
endmodule
EOF
run 3
grep -Fq 'sample.kept  passed' out
for prop in unsafe_guard looped; do
    grep -Fq "skipped assume sample.$prop: procedural control flow" err
done
for prop in direct nested; do
    grep -Fq "skipped assert sample.$prop: procedural control flow" err
    grep -q "sample.$prop  unknown .*unchecked" out
done

cat >sample.sv <<'EOF'
module sample(input clk, a, b);
    default clocking cb @(posedge clk); endclocking
    logic a1, b1;
    always_ff @(posedge clk) begin a1 <= a; b1 <= b; end
    sequence pair_ab; a ##1 b; endsequence
    negated: assert property (not (a && !a));
    named: assert property (pair_ab |-> a1);
    repeated: assert property (a[*2] |-> a1);
    guarded: assert property (a throughout (1 ##2 1) |-> a1);
    response: assert property (a |-> ##1 a1 ##1 1);
    both: assert property ((a |=> a1) and (b |=> b1));
    bad_right: assert property ((a |=> a1) and (b |=> !b1));
    bad_range: assert property (a ##[1:3] b |-> !b);
    bad_step: assert property (a |-> ##1 !a1 ##1 1);
    pulse: cover property (a ##1 !a);
    impossible: cover property (a ##1 !a1);
    joint: cover property ((a |=> a1) and (b |=> b1));
    disjoint: cover property ((a ##1 a1) and (!a ##2 1));
    unbounded: cover property (a ##[1:$] b);
endmodule
EOF
run 1
for prop in negated named repeated guarded response both; do
    grep -q "sample.$prop  passed .*  triggered$" out
done
for prop in bad_right bad_range bad_step; do grep -Fq "sample.$prop  refuted" out; done
grep -Fq 'sample.pulse  covered' out
grep -Fq 'sample.impossible  not covered' out
grep -Fq 'sample.joint  covered' out
grep -Fq 'sample.disjoint  not covered' out
grep -Fq 'skipped cover sample.unbounded: unbounded delay' err

cat >sample.sv <<'EOF'
module sample(input clk, a);
    logic q = 0;
    always_ff @(posedge clk) q <= a;
    always @(posedge clk) begin
        low: assert (!q);
        if (a) high: assert (!a);
        else off: assert (!a);
    end
    always_ff @(posedge clk) hit: cover (clk && a);
    initial cold: assert (0);
    always @(posedge clk) deferred: assert #0 (0);
    always @(posedge clk) repeat (2) looped: assert (0);
endmodule
EOF
run 1
for prop in low high; do grep -Fq "sample.$prop  refuted" out; done
grep -q 'sample.off  passed .*  triggered$' out
grep -Fq 'sample.hit  covered' out
for prop in cold deferred looped; do grep -q "sample.$prop  unknown .*unchecked" out; done

cat >sample.sv <<'EOF'
module sample(input clk, input [1:0] addr, input [31:0] data);
    (* anyconst *) wire [31:0] k, free_word;
    (* anyseq *) logic [31:0] s;
    (* anyseq *) wire tied;
    assign tied = 0;
    logic [31:0] r, mem [0:3];
    always_ff @(posedge clk) r <= r;
    default clocking cb @(posedge clk); endclocking
    assume property (k == 32'h12345678 && s[31:8] == 24'habcdef);
    assume property (data == r);
    choices: assert property ($stable(k) && !tied && k == 32'h12345678 && s[31:8] == 24'habcdef);
    constant_word: assert property ($stable(free_word));
    nonzero: cover property (free_word != 0);
    changes: cover property (1 |=> $changed(s));
    reg_zero: assert property (r == 0);
    mem_zero: assert property (mem[addr] == 0);
    history: assert property (r == $past(r) && data == r);
endmodule
EOF
run 1
for prop in choices history constant_word; do grep -q "sample.$prop  passed .*8x64 legal cycles" out; done
grep -Fq 'sample.changes  covered' out
grep -Fq 'sample.nonzero  covered' out
for prop in reg_zero mem_zero; do grep -Fq "sample.$prop  refuted" out; done
cp crisp-out/test/sample.reg_zero.vcd state.vcd
run 1
cmp state.vcd crisp-out/test/sample.reg_zero.vcd

# A later repair enables a decoded guard. Exercise both signed intervals and holds.
cat >sample.sv <<'EOF'
module sample(input CLK_i, rst_ni, input [31:0] data, tag, x, payload, input signed [31:0] b,
              input [7:0] op, input en, off, input [15:0] flags);
    default clocking cb @(posedge CLK_i); endclocking
    default disable iff (!rst_ni);
    wire load = op == 8'ha5;
    assume property (load |-> 16'hcafe == tag[31:16]);
    assume property (op == 8'ha5);
    assume property (en && !off && flags[0] && ~flags[1]);
    assume property (flags[15:2] inside {14'd942});
    assume property (1 |=> $stable({data, tag[15:0]}));
    assume property (1 |=> $past(payload, 1) == payload);
    assume property (b >= -100 && 100 >= b);
    assume property ($signed(x) >= -100);
    assume property ($signed(x) <= 100);
    interior: cover property (b > -100 && b < -1 && $signed(x) > 7);
    legal: assert property (load && tag[31:16] == 16'hcafe && en && !off && flags == 3769);
endmodule
EOF
run 0
grep -Fq 'inferred_reset rst_ni low' out
grep -Fq 'sample.interior  covered' out
grep -q 'sample.legal  passed .*8x64 legal cycles' out

# Keep default clocking for sampled values outside properties.
cat >sample.sv <<'EOF'
module sample(input clk_i, rst_i, input \data.in );
    default clocking cb @(posedge clk_i); endclocking
    // Verilator should never parse this as a directive.
    wire old = $past(\data.in );
    logic q;
    always_ff @(posedge clk_i or posedge rst_i) q <= rst_i ? 0 : \data.in ;
    follows: assert property (disable iff (rst_i) 1 |=> q == old);
endmodule
EOF
run 0
grep -Fq 'inferred_reset rst_i high' out
grep -q 'sample.follows  passed .*8x64 legal cycles  triggered' out

cat >sample.sv <<'EOF'
module sample(input a, output b);
    assign b = a;
    same: assert property (a |-> b);
    always_comb direct: assert (a == b);
endmodule
EOF
run 0
grep -q 'sample.same  passed .*8x64 legal cycles  triggered' out
grep -q 'sample.direct  passed .*8x64 legal cycles  triggered' out

cat >sample.sv <<'EOF'
module sample(input clk);
    int n = 0;
    always_ff @(posedge clk) n <= n + 1;
    assume property (@(posedge clk) n < 3);
    short_run: assert property (@(posedge clk) n < 4);
endmodule
EOF
run 3
grep -q 'short_run  unknown .*exhausted assumptions after 24 legal cycles' out

cat >sample.sv <<'EOF'
module sample(input clk, rst_n, x);
    always_comb assume (!x);
    assume property (@(posedge clk) x);
    safe: assert property (@(posedge clk) !x);
endmodule
EOF
run 3
grep -Fq 'CRISP_SIM_EXHAUSTED run=0 cycle=0 during reset' out
grep -q 'safe  unknown .*0 legal cycles  unchecked' out

sed -i '/always_comb/d' sample.sv
sed -i 's/mode simulate/mode kind/; s/depth 64/depth 2\nhaggis only/' test.salt
cat >haggis <<'PY'
#!/usr/bin/env python3
import json, sys
from pathlib import Path
r = json.loads(Path(sys.argv[3]).read_text())
traces = r["search"]["positive_traces"]
assert traces.keys() == {"prefix", "reset", "vcds"}
assert traces["prefix"] == "crisp_sim_tb.dut."
assert traces["reset"] == dict(signal="rst_n", active_low=True)
assert len(traces["vcds"]) == 8
for trace in traces["vcds"]:
    path = Path(trace)
    assert path.is_absolute()
    signals, values, edges = {}, {}, 0
    for line in path.read_text().splitlines():
        fields = line.split()
        if fields and fields[0] == "$var":
            signals[fields[3]] = fields[4]
        if line and line[0] in "01" and line[1:] in signals:
            signal = signals[line[1:]]
            values[signal] = line[0]
            if signal == "clk" and line[0] == "1" and values["rst_n"] == "1":
                assert values["x"] == "1"
                edges += 1
    assert edges == 256
out = Path(sys.argv[5])
out.mkdir(exist_ok=True)
goal = dict(property="sample.safe", outcome=dict(kind="unknown", reason="no contract"))
(out / "result.json").write_text(json.dumps(dict(version=3, outcomes=[goal])))
sys.exit(2)
PY
chmod +x haggis
CRISP_HAGGIS="$PWD/haggis" run 3
grep -Fq 'haggis: no contract' out
echo 'SVA simulation cases passed.'
