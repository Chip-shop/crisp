#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
# Strict native tasks use the standalone slang executable (spec 23).
slang=${CRISP_SLANG:-$root/src/components/slang/build/bin/slang}
if [[ ! -x $slang ]]; then
    echo "tests/front/run.sh: slang not found at $slang; run 'make' (or 'make slang') or set CRISP_SLANG" >&2
    exit 1
fi
if [[ $slang != /* ]]; then slang="$PWD/$slang"; fi
tmp_base=${TMPDIR:-$root/build}
mkdir -p -- "$tmp_base"
scratch=$(mktemp -d "$tmp_base/crisp-front.XXXXXXXX")
trap 'rm -r -- "$scratch"' EXIT
mkdir -p "$scratch"/{work,capture,cases/rtl,cases/props,tmp}
export TMPDIR="$scratch/tmp"
cp -- "$root/tests/front/fifo.salt" "$scratch/cases/"
sed 's/$/\r/' "$root/tests/front/fifo.salt" > "$scratch/cases/fifo-crlf.salt"
touch "$scratch/cases/rtl/fifo.sv" "$scratch/cases/props/fifo_props.sv" "$scratch/cases/exists.txt"
cd -- "$scratch/work"
capture="$scratch/capture"

cpus=
if [[ -r /proc/self/status ]]; then
    cpus=$(awk '/^Cpus_allowed_list:/ {
        n = split($2, ranges, ",")
        for (i = 1; i <= n; i++) {
            count = split(ranges[i], endpoints, "-")
            total += count == 2 ? endpoints[2] - endpoints[1] + 1 : 1
        }
        print total
    }' /proc/self/status)
fi
"$root/build/tests/test-front" ../cases "$capture/errors" "$cpus"
# The parser suite above covers explicit SMART selection. The standalone CLI
# checks below exercise EBMC without requiring the optional mining tools.
sed -i 's/^smart on/smart off/' "$scratch/cases/"fifo*.salt
cat > "$scratch/cases/rtl/fifo.sv" <<'SV'
module fifo(input wire clk, input wire rst_n);
    p_front: assert property (@(posedge clk) 1'b1);
endmodule
SV

# Successful task runs now produce a progress TSV in their output directories.
mkdir -p "$scratch/work/crisp-out"/{fifo,fifo-crlf}_{task1,task2}
snapshot() {
    (cd -- "$scratch" && find work cases "$@" -print0 | LC_ALL=C sort -z)
}

cli() {
    local expected=$1 status=0
    shift
    local -a filter=()
    if [[ $expected == 0 && ${1:-} == ../cases/*.salt ]]; then
        filter=(! -path 'work/crisp-out/*/progress-??????.tsv')
    fi
    snapshot "${filter[@]}" > "$capture/before"
    "$root/build/crisp" "$@" </dev/null > "$capture/out" 2> "$capture/err" || status=$?
    snapshot "${filter[@]}" > "$capture/after"
    cmp "$capture/before" "$capture/after"
    if [[ $status != "$expected" ]]; then
        cat "$capture/out" "$capture/err" >&2
        echo "crisp $*: expected exit $expected, got $status" >&2
        exit 1
    fi
    if [[ $expected == 0 ]]; then
        [[ ! -s $capture/err ]]
    else
        [[ ! -s $capture/out && $(wc -l < "$capture/err") == 1 ]]
        grep -q '^crisp: ' "$capture/err"
    fi
}

for file in fifo.salt fifo-crlf.salt; do
    cli 0 "../cases/$file"
    grep -Fxq task1 "$capture/out"
    grep -Fxq task2 "$capture/out"
    [[ $(grep -c 'fifo.p_front  proved' "$capture/out") == 2 ]]
    [[ $(tail -n 1 "$capture/out") == "2 tasks, 2 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 0 triggered, 0 not triggered, 0 never triggered, 2 unchecked" ]]
done
cli 0 ../cases/fifo.salt task2
grep -Fxq task2 "$capture/out"
grep -Fq 'frontend slang, multi-clock auto' "$capture/out"
if grep -Fq task1 "$capture/out"; then exit 1; fi
sed -i '/^\[options\]$/a task2: frontend native' ../cases/fifo.salt
cli 0 ../cases/fifo.salt task2
grep -Fq 'frontend native' "$capture/out"
grep -Fq 'fifo.p_front  proved' "$capture/out"
cli 2 ../cases/fifo.salt task3
grep -Fq task1 "$capture/err"
grep -Fq task2 "$capture/err"

while IFS=$'\t' read -r file line mention; do
    cli 2 "$file"
    grep -Fq -- "crisp: $file:$line:" "$capture/err"
    grep -Fq -- "$mention" "$capture/err"
done < "$capture/errors"

cli 2 ../cases/missing-sources.salt task2
grep -Fq 'no source files' "$capture/err"
grep -Fq task2 "$capture/err"
if grep -Eq ':[0-9]+:' "$capture/err"; then exit 1; fi

cli 2
cli 2 fifo.sv
cli 2 --foo
cli 2 --four-state ../cases/fifo.salt task2
grep -Fq 'four-state requires frontend slang' "$capture/err"
cli 2 absent.salt
cli 0 --help
grep -Fq 'FILE.salt [TASK...]' "$capture/out"
cli 0 --version
head -1 "$capture/out" | grep -Eqx 'crisp [^ ]+ \(([0-9a-f]{12}|unknown)(-dirty)?\)'
[[ $(sed -n '2,$p' "$capture/out" | cut -d' ' -f1 | tr '\n' ' ') == 'EBMC MALT slang ' ]]

# Install a copy of Crisp with a controlled source tree and sibling directory.
# Distinct diagnostics identify which executable was actually invoked.
layout="$scratch/lookup"
mkdir -p "$layout/build" overrides
cp -- "$root/build/crisp" "$layout/build/crisp"
sed 's/^smart off/smart on/' ../cases/fifo.salt > ../cases/mining.salt

stub() {
    mkdir -p -- "$(dirname -- "$1")"
    printf '#!/bin/sh\ncase "$0" in /*) ;; *) exit 1 ;; esac\necho "error: selected %s"\nexit 1\n' "$2" > "$1"
    chmod +x "$1"
}

selected() {
    local expected=$1 status=0
    shift
    env -u CRISP_SLANG -u CRISP_SMART -u CRISP_MALT "$@" "$layout/build/crisp" "$salt" "$task" \
        > "$capture/out" 2> "$capture/err" || status=$?
    if [[ $status != 2 ]] || ! grep -Fxq -- "error: selected $expected" "$capture/out" "$capture/err"; then
        cat "$capture/out" "$capture/err" >&2
        echo "executable lookup did not reach $expected (exit $status)" >&2
        exit 1
    fi
}

for tool in slang malt; do
    settings=()
    salt=$root/tests/cases/rtl-mode.salt
    task=legal
    fallback=src/components/slang/build/bin/slang
    variable=CRISP_SLANG
    if [[ $tool == malt ]]; then
        settings=("CRISP_SLANG=$slang" "PATH=$layout/tools")
        salt=../cases/mining.salt
        task=task1
        fallback=dist/bin/malt
        variable=CRISP_MALT
    fi
    stub "overrides/$tool" "$tool override"
    stub "$layout/build/$tool" "$tool sibling"
    stub "$layout/$fallback" "$tool source tree"
    selected "$tool override" "${settings[@]}" "$variable=overrides/$tool"
    if [[ $tool == malt ]]; then
        selected "malt override" "${settings[@]}" CRISP_SMART=overrides/malt
        selected "malt override" "${settings[@]}" CRISP_MALT=overrides/malt CRISP_SMART=missing
    fi
    selected "$tool sibling" "${settings[@]}"
    mv -- "$layout/build/$tool" "$layout/$tool"
    selected "$tool source tree" "${settings[@]}"
    if [[ $tool == malt ]]; then
        stub "$layout/tools/malt" "malt PATH"
        selected "malt PATH" "${settings[@]}"
        rm "$layout/tools/malt"
    fi
    mkdir -- "$layout/build/$tool"
    selected "$tool source tree" "${settings[@]}"
done
# Export just the requested safety cone, with switchable and permanently free inputs.
cat > export.sv <<'SV'
module sink(input bit a, b, spare, output bit y);
    assign y = a && b;
endmodule
module shell(input bit clk, rst, x, z, unused);
    bit y;
    sink u(x, z, unused, y);
    env: assume property (@(posedge clk) x);
    comb: assert property (@(posedge clk) y);
    seq: assert property (@(posedge clk) disable iff (rst) x |=> y == $past(x));
    hold: assert property (@(posedge clk) x ##1 x |=> $stable(y));
endmodule
SV
for label in comb seq hold; do
    cat > export.salt <<EOF
[options]
frontend slang
mode compose
goal shell.$label
[obligation candidate]
mode pdr
property shell.$label
cut u.a
cut u.spare
[obligation open]
mode pdr
property shell.$label
cut u.b
[files]
export.sv
[design]
top shell
clock clk
reset rst high
EOF
    "$root/build/crisp" --export-aiger cone.aig export.salt
    grep -aq '^aig ' cone.aig
    grep -aq "b0 .*shell\.$label" cone.aig
    grep -aq 'i[0-9]* .*u\.b' cone.aig
    if [[ $label != comb ]]; then grep -aq 'l0 ' cone.aig; fi
    grep -aq 'crisp::driver::.*u\.a' cone.aig
    grep -aq 'c[0-9]* .*env' cone.aig
    if grep -aEq 'crisp::driver::.*u\.(b|spare)' cone.aig; then exit 1; fi
done
# An export has only the logic of the property. The constraints that define free signals come in rounds: without
# them it has more runs, and never fewer.
cat > rounds.sv <<'SV'
module shell(input bit clk, rst, input bit [3:0] a, b, output bit [3:0] idle);
    bit [3:0] q;
    always_ff @(posedge clk) begin q <= a / b; idle <= idle + a; end
    seq: assert property (@(posedge clk) disable iff (rst) q <= 9);
endmodule
SV
sed -e 's/shell\.hold/shell.seq/; s/export\.sv/rounds.sv/; /^cut /d; /candidate/,/^property/!{/open/,/^property/d}' export.salt > rounds.salt
for rounds in 0 1 9; do
    "$root/build/crisp" --export-aiger "rounds$rounds.aig" --export-rounds "$rounds" rounds.salt
    head -n 1 "rounds$rounds.aig" | awk -v rounds="$rounds" '{ exit !($4 < 8 && ($8 > 0) == (rounds > 0)) }'
    if grep -aq 'l[0-9]* .*idle' "rounds$rounds.aig"; then exit 1; fi
    # The initial reset is a constraint about a signal that the property reads.
    [[ $rounds == 0 ]] || grep -aq 'l[0-9]* .*reset_done' "rounds$rounds.aig"
done
status=0
"$root/build/crisp" --export-aiger rounds.aig --export-rounds x rounds.salt >/dev/null 2>&1 || status=$?
[[ $status == 2 ]]

cat > routes.sv <<'SV'
typedef struct { bit [7:0] payload; bit [2:0] op; } fields_t;
module stage(input bit clk, rst, en, input bit [7:0] d, other, output bit [7:0] q);
    always_ff @(posedge clk) if (rst) q <= 0; else if (en) q <= d;
endmodule
module shell(input bit clk, rst, sel, input bit [7:0] a, b, input fields_t fields);
    wire [7:0] selected = sel ? a : b;
    wire [7:0] q;
    stage u(clk, rst, fields.op == 3'd1, selected, fields.payload, q);
    keep: assert property (@(posedge clk) !rst && fields.op == 3'd1 |=> q == $past(selected));
endmodule
SV
cat > routes.salt <<'EOF'
[options]
frontend slang
mode compose
goal shell.keep
[obligation close]
mode pdr
property shell.keep
cut u.d
cut u.other
cut u.en
cut u.q
cut u.absent
[files]
routes.sv
[design]
top shell
clock clk
EOF
"$root/build/crisp" --routes hints.tsv routes.salt
grep -Fx $'route\tu.d\t8\tnet:1:sel\tnet:8:a' hints.tsv
grep -Fx $'route\tu.d\t8\tnot net:1:sel\tnet:8:b' hints.tsv
grep -Fx $'route\tu.other\t8\ttrue\tnet:8:fields.payload' hints.tsv
grep -Fx $'route\tu.en\t1\ttrue\teq net:3:fields.op const:3:1' hints.tsv
grep -Fx $'step\tu.q\t8\tand not net:1:u.rst net:1:u.en\tnet:8:u.d' hints.tsv
if grep -q absent hints.tsv; then exit 1; fi
echo 'Front CLI tests passed (spec 9.1–9.13).'
