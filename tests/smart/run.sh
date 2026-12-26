#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
export TMPDIR="${TMPDIR:-$root/build}"
mkdir -p -- "$TMPDIR"
ulimit -c 0
work=$(mktemp -d "$TMPDIR/crisp-smart.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd -- "$work"

export CRISP_MALT="${CRISP_MALT:-$root/dist/bin/malt}"
crisp="$root/build/crisp"
slang=${CRISP_SLANG:-$root/src/components/slang/build/bin/slang}
mine=("$CRISP_MALT" mine --ebmc "$root/build/ebmc-slang" --jobs 2 --workdir work)

run() {
    local expected=$1 log=$2 status=0
    shift 2
    "$@" >"$log" 2>&1 || status=$?
    if [[ "$status" != "$expected" ]]; then
        cat "$log" >&2
        echo "Expected exit $expected, got $status: $*" >&2
        exit 1
    fi
}

cat > comb_xor.sv <<'SV'
module comb_xor(input a, b, output y);
  assign y = a ^ b;
endmodule
SV
run 0 comb.log "${mine[@]}" --output comb.sv comb_xor.sv
grep -Fq 'always_comb assert (y == (a ^ b));' comb.sv
"$slang" --quiet --top comb_xor comb.sv

cat > clocked_xor.sv <<'SV'
module clocked_xor(input clk, sample, a, b, output y);
  assign y = a ^ b;
endmodule
SV
for clock in clk sample; do
    options=()
    if [[ $clock == sample ]]; then options+=(--clock "$clock"); fi
    run 0 "$clock.log" "${mine[@]}" --output "$clock.sv" "${options[@]}" clocked_xor.sv
    grep -Fq "assert property (@(posedge $clock) (y == (a ^ b)));" "$clock.sv"
    "$slang" --quiet --top clocked_xor "$clock.sv"
done

cat > nor1.sv <<'SV'
module nor1(input CK, input a, input b, output reg q);
  wire n;
  nor g1(n, a, b);
  always @(posedge CK) q <= n;
endmodule
SV
run 0 nor1.log "${mine[@]}" --top nor1 --clock CK --output gate.sv nor1.sv
grep -Fq 'assert property (@(posedge CK) (n == !(a | b)));' gate.sv
"$slang" --quiet --top nor1 gate.sv

mkdir sample
cat > sample/rtl.sv <<'SV'
module review_xor(input clk, rst_n, a, b, output y);
  assign y = a ^ b;
  p_xor: assert property (@(posedge clk) y == (a ^ b));
endmodule
SV
echo 'package defs; localparam int W = 1; endpackage' > sample/defs.sv
cat > sample/mining.salt <<'SALT'
[files]
defs.sv
rtl.sv
[options]
smart on
veval off
mode bmc
depth 5
[resource]
thread 2
timeout 60
SALT
sed '/^defs.sv$/d' sample/mining.salt > sample/one-file.salt
for name in one-file mining; do
    run 0 "$name.log" "$crisp" "sample/$name.salt"
    grep -Fq 'review_xor.p_xor  passed' "$name.log"
    output=crisp-out/$name/smart_assertion.sv
    grep -Fq 'added to module review_xor.' "$output"
    grep -Fq 'assert property (@(posedge clk) (y == (a ^ b)));' "$output"
    "$slang" --quiet --top review_xor "$output"
done
grep -Fq 'package defs' crisp-out/mining/smart_assertion.sv
sed 's/^smart on/malt on/' sample/mining.salt > sample/reset.salt
printf '[design]\ntop review_xor\nclock clk\nreset rst_n low\n' >> sample/reset.salt
run 0 reset.log "$crisp" sample/reset.salt
grep -Fq '@(posedge clk) disable iff (!rst_n)' crisp-out/reset/smart_assertion.sv

echo 'module second(input a); endmodule' > sample/second.sv
sed '/^rtl.sv$/a second.sv' sample/mining.salt > sample/ambiguous.salt
run 2 ambiguous.log "$crisp" sample/ambiguous.salt
grep -Fq 'multiple top-level modules review_xor second; specify --top' ambiguous.log
[[ ! -e crisp-out/ambiguous/smart_assertion.sv ]]

# Only the requested include directory and both defines produce y = a & b.
mkdir -p pp/include
printf '`define PP_AND(x, y) ((x) & (y))\n' > pp/include/pp_defs.vh
cat > pp/pp.sv <<'SV'
`include "pp_defs.vh"
module pp(input a, input b, output y);
`ifdef PP_GUARD
  assign y = `PP_AND(a, b) ^ `PP_FLIP;
`else
  assign y = a | b;
`endif
  always_comb p: assert (y == (a & b));
endmodule
SV
cat > pp/pp.salt <<'SALT'
[files]
pp.sv
[design]
top pp
include include
define PP_GUARD
define PP_FLIP 1'b0
[options]
smart on
veval off
mode bmc
depth 5
[resource]
thread 2
timeout 60
SALT
run 0 pp.log "$crisp" pp/pp.salt
grep -Fq 'pp.p  passed' pp.log
grep -Eq 'assert \(!\(y\) \|\| \((a|b)\)\)' crisp-out/pp/smart_assertion.sv
"$slang" --quiet --top pp crisp-out/pp/smart_assertion.sv

# Exercise the sibling EBMC passed by Crisp, including stale output cleanup.
cp "$crisp" ./crisp
printf '#!/bin/sh\necho "engine failure" >&2\nexit 6\n' > ebmc-slang
chmod +x ebmc-slang
run 2 error.log env CRISP_SLANG="$slang" ./crisp sample/mining.salt
grep -Fq 'engine failure' error.log
grep -Fq 'SMART mining failed' error.log
[[ ! -e crisp-out/mining/smart_assertion.sv ]]

sed 's/timeout 60/timeout 1/' sample/mining.salt > sample/timeout.salt
printf '#!/bin/sh\nsleep 10\n' > slow
chmod +x slow
run 2 timeout.log env CRISP_MALT="$work/slow" "$crisp" sample/timeout.salt
grep -Fq 'SMART exceeded the task timeout' timeout.log
[[ ! -e crisp-out/timeout/smart_assertion.sv ]]
echo 'MALT mining, SALT integration, engine error and timeout regressions passed.'
