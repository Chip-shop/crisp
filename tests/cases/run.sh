#!/usr/bin/env bash
set -Eeuo pipefail
ulimit -c 0
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
# level word runs EBMC with yices (spec 19); the tests need it.
if ! command -v yices-smt2 >/dev/null; then
    echo 'tests/cases/run.sh: yices-smt2 not found in PATH; install yices or add its directory to PATH' >&2
    exit 1
fi
# The kind/PDR Büchi conversion needs Spot's ltl2tgba.
if ! command -v ltl2tgba >/dev/null; then
    echo "tests/cases/run.sh: ltl2tgba not found in PATH; install Spot or add its bin directory to PATH" >&2
    exit 1
fi
# Strict native tasks run standalone slang before EBMC (spec 23).
slang=${CRISP_SLANG:-$root/src/components/slang/build/bin/slang}
if [[ ! -x $slang ]]; then
    echo "tests/cases/run.sh: slang not found at $slang; run 'make' (or 'make slang') or set CRISP_SLANG" >&2
    exit 1
fi
tmp_base=${TMPDIR:-$root/build}
mkdir -p -- "$tmp_base"
work=$(mktemp -d "$tmp_base/crisp-cases.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
mkdir -p "$work/tmp"
export TMPDIR="$work/tmp"
cd -- "$work"

report_failure() {
    local status=$1 line=$2 task=
    # Let the parent report a failed assignment or pipeline once.
    if (( BASH_SUBSHELL != 0 )); then return 0; fi
    if [[ -r out ]]; then
        task=$(sed -n 's|^  progress  crisp-out/\([^/]*\)/progress-[^/]*\.tsv$|\1|p' out) || task=
        if [[ $task == *$'\n'* ]]; then task=; fi
    fi
    printf '%s:%s: check failed (exit %s)%s\n' \
        "$root/tests/cases/run.sh" "$line" "$status" "${task:+ after task $task}" >&2 || :
}
trap 'report_failure "$?" "$LINENO"' ERR

token=../../examples/token/token
run() {
    local expected=$1 design=$2 status=0
    shift 2
    timeout 11 "$root/build/crisp" "$root/tests/cases/$design.salt" "$@" >out 2>err || status=$?
    if [[ $status != "$expected" ]]; then
        cat out err >&2
        echo "$design $*: expected exit $expected, got $status" >&2
        exit 1
    fi
}

has() {
    if ! grep -Fq -- "$1" "${2:-out}"; then
        cat out err >&2
        echo "missing: $1" >&2
        exit 1
    fi
}

progress_file() {
    sed -n 's/^  progress  //p' out
}

has_vacuity() {
    local property=$1 verdict=$2 state=$3
    if ! awk -v property="$property" -v verdict="$verdict" -v state="$state" '
        $1 == property && $2 == verdict && substr($0, length($0) - length(state) - 1) == "  " state { found++ }
        END { exit found != 1 }
    ' out || ! awk -F '\t' -v property="$property" -v verdict="$verdict" -v state="$state" '
        $1 == "final" && $2 == property && $4 == verdict && $6 == state { found++ }
        END { exit found != 1 }
    ' "$(progress_file)"; then
        cat out err "$(progress_file)" >&2
        echo "missing verdict/vacuity for $property: $verdict / $state" >&2
        exit 1
    fi
}

valid_vcd() {
    awk '
        $1 == "$scope" {depth++}
        $1 == "$upscope" {if (--depth < 0) invalid=1}
        $1 == "$var" {ids[$4]=1}
        $1 == "$enddefinitions" && $2 == "$end" && depth == 0 {header=1}
        /^#0$/ && header {started=1}
        started && /^[01xz]/ && (substr($1,2) in ids) {values++}
        started && /^b[01xz]+ / && ($2 in ids) {values++}
        END {exit !(header && started && values && !invalid)}
    ' "$1"
}

run 0 "$token" prove
has 'token_formal.p_no_conflict  proved'
journal=$(progress_file)
[[ $journal == crisp-out/token_prove/progress-*.tsv ]]
grep -Fxq $'final\ttoken_formal.p_no_conflict\t\tproved\t\tunchecked' "$journal"
run 3 "$token" induction
has 'token_formal.p_no_conflict  unknown'
has 'k-induction inconclusive at depth 5'
run 0 "$token" bounded
has 'token_formal.p_no_conflict  passed'
has 'bmc depth 10'
has '1 task, 0 proved, 1 passed, 0 refuted, 0 unknown'

wave=crisp-out/token_bug/token_formal.p_no_conflict.vcd
mkdir -p "$(dirname "$wave")"
echo stale > "$wave"
echo keep > crisp-out/token_bug/unrelated
run 1 "$token" bug
has 'token_formal.p_no_conflict  refuted'
has "$wave"
valid_vcd "$wave"
[[ $(cat crisp-out/token_bug/unrelated) == keep ]]

run 0 counter correct
has 'counter.p_range  proved'
run 1 counter bug
has 'counter.p_range  refuted'
valid_vcd crisp-out/counter_bug/counter.p_range.vcd
run 1 counter ic3
has 'counter.p_range  refuted'
has 'counter.p_stop  proved'
journal=$(progress_file)
grep -Fxq $'final\tcounter.p_range\t\trefuted\tcrisp-out/counter_ic3/counter.p_range.vcd\ttriggered' "$journal"
grep -Fxq $'final\tcounter.p_stop\t\tproved\t\tunchecked' "$journal"
valid_vcd crisp-out/counter_ic3/counter.p_range.vcd

run 0 reset with_reset
has 'reset_counter.p_range  proved'
run 1 reset without_reset
has 'reset_counter.p_range  refuted'
valid_vcd crisp-out/reset_without_reset/reset_counter.p_range.vcd

for mode in bmc kind pdr bmc_word kind_word; do
    run 1 reset-low "$mode"
    has 'top.p  refuted'
    wave="crisp-out/reset-low_$mode/top.p.vcd"
    valid_vcd "$wave"
    certificate=1
    if [[ $mode == bmc* ]]; then certificate=0; fi
    awk -v fixture=reset-low -v require_certificate="$certificate" -f "$root/tests/cases/check-witness.awk" "$wave"
done
# A real witness with the opposite reset polarity must fail the same validator.
printf '[files]\n%s\n[design]\nreset rst_n high\n[options]\nmode kind\ndepth 3\n' \
    "$root/tests/cases/reset-low.sv" > reversed-reset.salt
status=0
timeout 11 "$root/build/crisp" reversed-reset.salt >out 2>err || status=$?
[[ $status == 1 ]]
has 'top.p  refuted'
wave="crisp-out/reversed-reset/top.p.vcd"
valid_vcd "$wave"
if awk -v fixture=reset-low -v require_certificate=1 -f "$root/tests/cases/check-witness.awk" "$wave" 2>reversed-reset.err; then
    echo 'reset-low validator accepted a witness with the opposite reset polarity' >&2
    exit 1
fi
has 'expected active-low reset at #0' reversed-reset.err
for mode in bmc bmc_word; do
    run 0 reset-high "$mode"
    has 'top.p  passed'
done
for mode in kind pdr kind_word; do
    run 0 reset-high "$mode"
    has 'top.p  proved'
done

invalid="$root/tests/cases/reset-invalid.salt"
rejected_reset() {
    local task=$1 line=$2 message=$3
    run 2 reset-invalid "$task"
    has "$invalid:$line: $message" err
    [[ $(wc -l < err) == 1 ]]
    has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
}
rejected_reset register 15 "reset 'busy' is a register, not an input of top"
rejected_reset wire 18 "reset 'internal' is an internal signal, not an input of top"
rejected_reset output 20 "reset 'outgoing' is an output port, not an input of top"
rejected_reset inout 22 "reset 'bidir' is an inout port, not an input of top"
rejected_reset wide 24 "reset 'wide' is a 2-bit input of top; expected a 1-bit input"
rejected_reset missing 26 "reset 'absent' does not exist in top"
rejected_reset missing_default 27 "reset 'absent' does not exist in any top-level module"
run 2 reset-invalid register valid
has "$invalid:15: reset 'busy' is a register" err
has '2 tasks, 0 proved, 0 passed, 1 refuted, 0 unknown'

# An explicit SMART run also gets the source-located error before it can
# consume the invalid reset, even if no SMART executable is installed.
printf '[files]\n%s\n[design]\nreset busy low\n[options]\nsmart on\n' "$root/tests/cases/reset-invalid.sv" > smart-reset.salt
status=0
CRISP_SMART="$work/missing-smart" "$root/build/crisp" smart-reset.salt >out 2>err || status=$?
[[ $status == 2 && $(wc -l < err) == 1 ]]
has "smart-reset.salt:4: reset 'busy' is a register" err
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'

for name in 'u_core.rst' 'rst==0'; do
    printf '[files]\n%s\n[design]\nreset %s low\n' "$root/tests/cases/reset-high.sv" "$name" > invalid-name.salt
    status=0
    "$root/build/crisp" invalid-name.salt >out 2>err || status=$?
    [[ $status == 2 && $(wc -l < err) == 1 && ! -s out ]]
    has 'invalid-name.salt:4:' err
    has "invalid name '$name'" err
done

run 3 "$token" prove induction
has 'token_formal.p_no_conflict  proved'
has 'token_formal.p_no_conflict  unknown'
has '2 tasks, 1 proved, 0 passed, 0 refuted, 1 unknown'
run 0 "$token" prove bounded
has 'token_formal.p_no_conflict  proved'
has 'token_formal.p_no_conflict  passed'
has '2 tasks, 1 proved, 1 passed, 0 refuted, 0 unknown'

run 3 empty
has 'no assertions'
run 1 constant
has 'empty.p_false  refuted'
wave=crisp-out/constant/empty.p_false.vcd
valid_vcd "$wave"
# This marker is emitted by the backend's empty-assignments renderer.
has '$scope module ebmc $end' "$wave"
has '$comment finite witness with proved total extension $end' "$wave"
has '1!' "$wave"
run 1 bdd-witness
has '2 refuted, 0 unknown'
wave=crisp-out/bdd-witness/ctl_witness.eventually_finishes.vcd
valid_vcd "$wave"
has '$comment witness loop ' "$wave"
has $'final\tctl_witness.eventually_finishes\t\trefuted\t'"$wave" "$(progress_file)"
has $'final\tctl_witness.finishes_in_phase\t\trefuted\texact BDD verdict (no certified waveform)' "$(progress_file)"
[[ ! -e crisp-out/bdd-witness/ctl_witness.finishes_in_phase.vcd ]]
run 2 syntax
has 'syntax.sv' err
grep -Eq '(line |:)2([^0-9]|$)' err
run 3 timeout
has 'multiply.p_commutes  unknown'
has 'timeout after 1 s'
run 2 param
has 'param WIDTH is not supported' err
run 0 bmc-passed bmc
has 'bmc_passed.p_below_limit  passed'
has 'bmc depth 10'
has '1 task, 0 proved, 1 passed, 0 refuted, 0 unknown'
run 3 bmc-passed kind
has 'bmc_passed.p_below_limit  unknown'
has 'k-induction inconclusive at depth 5'
has '1 task, 0 proved, 0 passed, 0 refuted, 1 unknown'
run 3 bmc-passed
has '2 tasks, 0 proved, 1 passed, 0 refuted, 1 unknown'

for task in hold sequence; do
    run 0 undriven-value "$task"
    has 'undriven_value.p_nonzero  proved'
    has 'crisp: warning: undriven undriven_value.en at ' err
    has 'undriven-value.sv:2' err
done
run 2 undriven-value reject
has "crisp: error: undriven undriven_value.en at $root/tests/cases/undriven-value.sv:2" err
has "crisp: error: undriven undriven_value.bus[3] at $root/tests/cases/undriven-value.sv:3" err
[[ $(grep -c '^crisp: error: undriven ' err) == 2 ]]
if grep -Fq 'crisp: warning:' err; then
    cat out err >&2
    echo 'undriven error emitted a warning' >&2
    exit 1
fi
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
if grep -Fq 'undriven_value.p_nonzero' out; then
    cat out err >&2
    echo 'undriven error started verification' >&2
    exit 1
fi

run 2 undriven-value hold reject
has '2 tasks, 1 proved, 0 passed, 0 refuted, 0 unknown'
has 'crisp: warning: [hold] undriven undriven_value.en at ' err
has 'crisp: error: [reject] undriven undriven_value.en at ' err
[[ $(grep -c '^crisp: warning: \[hold\] undriven ' err) == 2 ]]
[[ $(grep -c '^crisp: error: \[reject\] undriven ' err) == 2 ]]
# A Yosys (* allconst *) binder is universal; as an undriven net or a port, p_max was refuted.
for case in 'net 12' 'first_port 3' 'later_port 7'; do
    read -r task line <<< "$case"
    run 2 allconst "$task"
    has "allconst.sv line $line: unsupported (* allconst *) on b: universal quantification is not supported" err
    has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
done
# Before EBMC #120, an (* anyseq *) net under 'undriven const' was constant and p_seq was proved.
run 1 allconst anyseq
has 'allconst_binder.p_seq  refuted'

run 0 undriven-temporal hold
has 'undriven_temporal.p_stable  proved'
has 'crisp: warning: undriven undriven_temporal.en at ' err
run 1 undriven-temporal default
has 'undriven seq'
has 'undriven_temporal.p_stable  refuted'
has 'crisp: warning: undriven undriven_temporal.en at ' err

for task in mixed seq_override; do
    run 1 undriven-temporal "$task"
    has 'undriven_temporal.p_stable  proved'
    has 'undriven_temporal.p_fresh_stable  refuted'
    has 'undriven_temporal.p_always_zero  refuted'
    has 'undriven_temporal.p_always_one  refuted'
done
run 2 undriven-temporal driven
has "undriven override 'undriven_temporal.partial' does not name a wholly undriven net" err
for case in 'alias_bus bus' 'alias_pin child.pin'; do
    read -r task signal <<< "$case"
    run 2 undriven-temporal "$task"
    has "undriven override 'undriven_temporal_inout.$signal' does not support aliases connected through an inout port" err
done

run 0 undriven-clean
has '3 tasks, 3 proved, 0 passed, 0 refuted, 0 unknown'
[[ ! -s err ]]

# Spec 20: properties PATTERN selects the assertions that are checked.
reported() {
    local status=$1 task=$2 verdict=$3
    shift 3
    run "$status" properties "$task"
    for name in "$@"; do has "  $name  $verdict"; done
    if [[ $(grep -c '^  top\.' out) != $# ]]; then
        cat out err >&2
        echo "properties $task: expected exactly $# reported assertions" >&2
        exit 1
    fi
}
selected() {
    local task=$1
    shift
    reported 0 "$task" passed "$@"
    has "1 task, 0 proved, $# passed, 0 refuted, 0 unknown"
}
selected one top.p_one
has '  properties  top.p_one'
selected union top.p_one top.p_two
has '  properties  top.p_one  top.p_two'
selected top_only top.p_one top.p_two top.p_still
selected deep top.u_leaf.q_leaf top.p_one top.p_two top.p_still 'top.g[0].p_gen' 'top.g[1].p_gen'
selected sub top.u_leaf.q_leaf
selected generate 'top.g[0].p_gen'
selected literal top.u_leaf.q_leaf 'top.g[1].p_gen'
selected single top.p_one
# p_still holds only under the assumption, which stays in effect.
selected assumed top.p_still
sed '/en_low: assume/d' "$root/tests/cases/properties.sv" > unassumed.sv
printf '[files]\n%s\n[design]\ntop top\n[options]\nmode bmc\nproperties top.p_still\n' "$work/unassumed.sv" > unassumed.salt
status=0
timeout 11 "$root/build/crisp" unassumed.salt >out 2>err || status=$?
[[ $status == 1 ]]
has 'top.p_still  refuted'
reported 0 pdr proved top.p_one top.p_two top.p_still
has '1 task, 3 proved, 0 passed, 0 refuted, 0 unknown'

# Preserve temporal assumptions, target names, and independent PDR witnesses.
for mode in kind pdr; do
    run 0 buechi "$mode"
    has 'buechi.p_quiet  proved'
    run 1 buechi "free_$mode"
    has 'buechi.p_quiet  refuted'
    valid_vcd "crisp-out/buechi_free_$mode/buechi.p_quiet.vcd"
done
run 1 buechi multi_pdr
has 'buechi.p_quiet  proved'
has 'buechi.p_next  refuted'
has 'buechi.p_later  refuted'
has '1 task, 1 proved, 0 passed, 2 refuted, 0 unknown'
for case in 'p_next 1' 'p_later 0'; do
    read -r target choose_next <<< "$case"
    wave="crisp-out/buechi_multi_pdr/buechi.$target.vcd"
    valid_vcd "$wave"
    awk -v fixture=buechi -v require_certificate=1 -v choose_next="$choose_next" -f "$root/tests/cases/check-witness.awk" "$wave"
done
if awk -v fixture=buechi -v require_certificate=1 -v choose_next=1 -f "$root/tests/cases/check-witness.awk" \
    crisp-out/buechi_multi_pdr/buechi.p_later.vcd 2>wrong-target.err; then
    echo 'PDR witness validator accepted the other target waveform' >&2
    exit 1
fi
has 'wrong initial reset or target choice' wrong-target.err
run 2 buechi unsupported_contract
has 'unsupported Buechi assumption buechi.live' err

# An outstanding assumption cannot justify a refutation with no legal continuation.
for window in one eight; do
    delay=1
    if [[ $window == eight ]]; then delay=8; fi
    for mode in kind pdr; do
        locked="${window}_locked_$mode"
        allowed="${window}_allowed_$mode"
        run 3 terminal-obligation "$locked"
        has 'tail.unreachable  unknown'
        [[ ! -e "crisp-out/terminal-obligation_$locked/tail.unreachable.vcd" ]]
        run 1 terminal-obligation "$allowed"
        has 'tail.unreachable  refuted'
        wave="crisp-out/terminal-obligation_$allowed/tail.unreachable.vcd"
        valid_vcd "$wave"
        awk -v fixture=terminal -v require_certificate=1 -v delay="$delay" -f "$root/tests/cases/check-witness.awk" "$wave"
    done
done

# The same bounded task also checks a finite antecedent. Its completion
# cannot authorize publishing another goal's uncertified prefix.
run 3 terminal-obligation one_locked_word_bmc
has 'tail.unreachable  unknown'
has 'tail.match_trip  passed'
journal=$(progress_file)
# The unknown detail carries EBMC's certification reason tag.
grep -Fxq $'final\ttail.unreachable\t\tunknown\tEBMC: INCONCLUSIVE: no-witness-loop\tunchecked' "$journal"
grep -Fxq $'final\ttail.match_trip\t\tpassed\tbmc depth 10\ttriggered' "$journal"
[[ ! -e crisp-out/terminal-obligation_one_locked_word_bmc/tail.unreachable.vcd ]]
# A Spot that fails leaves the temporal assumption unlowered.
mkdir -p failing-spot
printf '#!/bin/sh\nexit 1\n' > failing-spot/ltl2tgba
chmod +x failing-spot/ltl2tgba
status=0
PATH="$work/failing-spot:$PATH" timeout 11 "$root/build/crisp" "$root/tests/cases/terminal-obligation.salt" \
    one_locked_word_bmc >out 2>err || status=$?
[[ $status == 3 ]]
has 'tail.unreachable  unknown'
has 'EBMC: INCONCLUSIVE: assumption-lowering-failed'
has 'tail.match_trip  passed'
# A solver error in the lasso query (the r4 case, there out of memory).
mkdir -p lasso-error
printf '#!/bin/sh\nif grep -q "ebmc::witness_loop::" "$1"; then exit 1; fi\nexec %q "$@"\n' "$(command -v yices-smt2)" > lasso-error/yices-smt2
chmod +x lasso-error/yices-smt2
status=0
PATH="$work/lasso-error:$PATH" timeout 11 "$root/build/crisp" "$root/tests/cases/terminal-obligation.salt" \
    one_locked_word_bmc >out 2>err || status=$?
[[ $status == 3 ]]
has 'EBMC: INCONCLUSIVE: lasso-solver-error'
has 'tail.match_trip  passed'
# PDR refutes at frame 60, beyond the 48 transitions certification searches.
run 3 certification-tags deep_pdr
has 'tags.deep  unknown'
has 'EBMC: INCONCLUSIVE: no-full-model-prefix'
[[ ! -e crisp-out/certification-tags_deep_pdr/tags.deep.vcd ]]
# The k-induction base finds the same counterexample and certifies it (frame 60).
run 1 certification-tags deep_kind
has 'tags.deep  refuted'
[[ -s crisp-out/certification-tags_deep_kind/tags.deep.vcd ]]
run 1 terminal-obligation one_allowed_word_bmc
has 'tail.unreachable  refuted'
has 'tail.match_trip  passed'
wave=crisp-out/terminal-obligation_one_allowed_word_bmc/tail.unreachable.vcd
valid_vcd "$wave"
awk -v fixture=terminal -v require_certificate=1 -v delay=1 -v bound=10 -f "$root/tests/cases/check-witness.awk" "$wave"
journal=$(progress_file)
grep -Fxq $'final\ttail.unreachable\t\trefuted\t'"$wave"$'\ttriggered' "$journal"
grep -Fxq $'final\ttail.match_trip\t\tpassed\tbmc depth 10\ttriggered' "$journal"

# Keep the same assumption through both queries, including at a veval landing.
for mode in kind pdr local_kind local_pdr; do
    run 0 vacuity-buechi "$mode"
    has_vacuity vacuity_monitor.leaf.blocked proved 'never triggered'
    has_vacuity vacuity_monitor.leaf.captured proved 'never triggered'
    has_vacuity vacuity_monitor.leaf.allowed proved triggered
    has '1 task, 3 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 1 triggered, 0 not triggered, 2 never triggered, 0 unchecked'
    run 0 vacuity-buechi "free_$mode"
    has '1 task, 3 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 3 triggered, 0 not triggered, 0 never triggered, 0 unchecked'
done
run 1 vacuity-buechi multi
has '1 task, 3 proved, 0 passed, 2 refuted, 0 unknown; vacuity: 3 triggered, 0 not triggered, 2 never triggered, 0 unchecked'
for case in 'next_bad 1' 'later_bad 2'; do
    read -r target delay <<< "$case"
    wave="crisp-out/vacuity-buechi_multi/vacuity_monitor.$target.vcd"
    valid_vcd "$wave"
    awk -v fixture=vacuity-buechi -v require_certificate=1 -v delay="$delay" -f "$root/tests/cases/check-witness.awk" "$wave"
done

properties="$root/tests/cases/properties.salt"
for unmatched in 'nomatch 34 top.absent*' 'dot 35 top?p_one' 'literal_miss 39 top.u_leaf.q_leag'; do
    read -r task line pattern <<< "$unmatched"
    reported 2 "$task" -
    has "$properties:$line: [options] properties: pattern '$pattern' matches no assertion" err
    [[ $(wc -l < err) == 1 ]]
    has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
done

while read -r task expected; do
    run 0 trailing-properties "$task"
    actual=$(awk -F '\t' '$1 == "final" && $4 == "passed" {print $2}' "$(progress_file)" | LC_ALL=C sort | paste -sd ' ')
    [[ $actual == "$expected" ]]
done <<'MATCHES'
empty top.p_one
prefix top.p_one top.p_still top.p_two
recursive top.u_leaf.q_leaf
brackets top.g[1].p_gen
middle top.u_leaf.q_leaf
MATCHES
for unmatched in 'dot top.u_*' 'case Top.*'; do
    read -r task pattern <<< "$unmatched"
    run 2 trailing-properties "$task"
    salt="$root/tests/cases/trailing-properties.salt"
    line=$(grep -nF "$task: properties $pattern" "$salt" | cut -d: -f1)
    has "$salt:$line: [options] properties: pattern '$pattern' matches no assertion" err
    [[ $(wc -l < err) == 1 ]]
done

# The patterns for all tasks and for one task merge in file order.
printf '[tasks]\nwith\nwithout\n[files]\n%s\n[design]\ntop top\n[options]\nmode bmc\nwith: properties top.p_two\nproperties top.p_one\n' \
    "$root/tests/cases/properties.sv" > merged.salt
status=0
timeout 11 "$root/build/crisp" merged.salt >out 2>err || status=$?
[[ $status == 0 ]]
has '  properties  top.p_two  top.p_one'
has '2 tasks, 0 proved, 3 passed, 0 refuted, 0 unknown'

# Spec 19: level word uses EBMC's word-level SMT with yices.
marker=$(mktemp "$work/marker.XXXXXXXX")
mkdir -p empty-tmp
for task in ram_word ram_auto; do
    TMPDIR="$work/empty-tmp" run 1 level-word "$task"
    has 'ram_word.p_written  passed'
    has 'bmc depth 10'
    has 'ram_word.p_untouched  refuted'
    wave="crisp-out/level-word_$task/ram_word.p_untouched.vcd"
    valid_vcd "$wave"
    # The two solver selections have the same deterministic prefix. Each
    # witness may then close at its own valid loop frame.
    awk -v fixture=ram -v bound=10 -v require_certificate=1 -f "$root/tests/cases/check-witness.awk" "$wave"
done
# The solver uses a private directory inside the run's output directory.
[[ -z $(ls -A empty-tmp) ]]
if [[ -n $(find /tmp -maxdepth 1 -newer "$marker" -name 'smt2_dec_*' 2>/dev/null) ]]; then
    echo 'level word left SMT files in /tmp' >&2
    exit 1
fi
run 1 level-word counter_bmc
has 'level word'
has 'counter.p_range  refuted'
has 'counter.p_stop  passed'
[[ $(grep '^#' crisp-out/level-word_counter_bmc/counter.p_range.vcd | tail -n 1) == '#10' ]]
run 1 level-word counter_kind
has 'counter.p_range  refuted'
has 'counter.p_stop  proved'

# A timeout ends yices with the task.
run 3 level-word factor
has 'factor.p_no_factors  unknown'
has 'timeout after 2 s'
# The CLI accounts for a timeout; EBMC did not deliver a property verdict.
[[ $(wc -l < "$(progress_file)") == 1 ]]
# oss-cad-suite starts yices through its loader, so match the command line.
for pid in $(pgrep -f yices-smt2 || true); do
    if [[ $(readlink "/proc/$pid/cwd" 2>/dev/null) == "$work"* ]]; then
        echo "yices-smt2 $pid left after the timeout" >&2
        exit 1
    fi
done

# Inspect the live SMT input and leave extra files that require parent cleanup.
# Keep the solver alive on timeout and after killing its EBMC parent.
mkdir -p cleanup-solver crisp-out/level-word_factor/tmp
touch "$TMPDIR/keep" crisp-out/level-word_factor/tmp/smt2_dec_problem_keep
cat > cleanup-solver/yices-smt2 <<'SOLVER'
#!/usr/bin/env bash
set -eu
[[ $1 == "$TMPDIR"/smt2_dec_problem_* && -s $1 && $PWD == "$TMPDIR" ]]
touch "$TMPDIR/smt2_dec_stdout_leftover" relative-dump.smt2
printf '%s\n' "$TMPDIR" >> "$CLEANUP_TRACE"
case $CLEANUP_MODE in
    normal) exec "$CLEANUP_REAL_YICES" "$@" ;;
    killed) kill -KILL "$PPID" ;;
esac
exec sleep 15
SOLVER
chmod +x cleanup-solver/yices-smt2
export CLEANUP_REAL_YICES=$(command -v yices-smt2) CLEANUP_TRACE="$work/cleanup-trace"
rm crisp-out/level-word_ram_word/ram_word.p_untouched.vcd
for cleanup_mode in normal timeout killed; do
    case $cleanup_mode in
        normal) task=ram_word; expected=1 ;;
        timeout) task=factor; expected=3 ;;
        killed) task=factor; expected=2 ;;
    esac
    : > "$CLEANUP_TRACE"
    CLEANUP_MODE=$cleanup_mode PATH="$work/cleanup-solver:$PATH" run "$expected" level-word "$task"
    case $cleanup_mode in
        normal) valid_vcd crisp-out/level-word_ram_word/ram_word.p_untouched.vcd ;;
        timeout) has 'timeout after 2 s' ;;
        killed) has 'EBMC terminated by signal 9' err ;;
    esac
    [[ -s $CLEANUP_TRACE && -s $(progress_file) ]]
    while IFS= read -r solver_tmp; do
        [[ $solver_tmp == "$work/crisp-out"/.crisp-ebmc.*/tmp.* ]]
        [[ ! -e $solver_tmp && ! -e ${solver_tmp%/*} ]]
    done < "$CLEANUP_TRACE"
done
[[ -f $TMPDIR/keep && -f crisp-out/level-word_factor/tmp/smt2_dec_problem_keep ]]

# Under 'ram 512M' the solver gets at most 256 MiB. A mapping that large
# cannot fit alongside the interpreter, regardless of Python's usual size.
# The failed mapping is an unknown. With the inherited 512 MiB, run Yices.
mkdir -p ram-total
cat > ram-total/yices-smt2 <<'SOLVER'
#!/usr/bin/env bash
exec python3 -c 'import mmap, os, sys; m = mmap.mmap(-1, 256 << 20); os.execv(os.environ["RAM_TOTAL_YICES"], ["yices-smt2"] + sys.argv[1:])' "$@"
SOLVER
chmod +x ram-total/yices-smt2
# Under bmc and under k-induction (the base), the out of memory is neither passed, proved
# nor 'k-induction inconclusive', and the antecedent vacuity stays unchecked.
for task in ram_total ram_kind; do
    RAM_TOTAL_YICES=$(command -v yices-smt2) PATH="$work/ram-total:$PATH" run 3 level-word $task
    [[ $(grep -c '^  ram_word\.p_[a-z]*  unknown  .* s  EBMC: INCONCLUSIVE: out of memory  unchecked$' out) == 2 ]]
done

# The SMT2 Boolean store fix makes the word and auto paths agree.
for level in word auto; do
    run 1 yices-unsupported "bool_$level"
    has 'bool_memory.p_written  passed'
    has 'bool_memory.p_equal  refuted'
done

# So do they on a two-dimensional array, whose constant value EBMC lists cell by cell.
for level in word auto; do
    run 1 yices-unsupported "grid_$level"
    has 'grid.p_kept  passed'
    has 'grid.p_zero  refuted'
done

# A formula that Yices rejects gives an error and no verdict. This solver answers
# every query as Yices 2.6 answers a quantified one.
mkdir -p rejecting
cat > rejecting/yices-smt2 <<'SOLVER'
#!/bin/sh
echo '(error "quantifiers are not allowed in logic QF_AUFBV")'
SOLVER
chmod +x rejecting/yices-smt2
PATH="$work/rejecting:$PATH" run 2 yices-unsupported grid_word
has 'crisp: grid.p_kept: ' err
has 'FAILURE' err
if grep -Eq '  (proved|passed|refuted)  ' out; then
    cat out err >&2
    echo 'yices-unsupported grid_word: expected no verdict' >&2
    exit 1
fi
has '1 task, 0 proved, 0 passed, 0 refuted, 2 unknown'

# Without yices-smt2 on PATH, the task is not solved.
mkdir -p no-yices
status=0
timeout 11 env PATH="$work/no-yices" "$root/build/crisp" "$root/tests/cases/level-word.salt" ram_word >out 2>err || status=$?
[[ $status == 2 ]]
has "crisp: $root/tests/cases/level-word.salt:32: [options] level word: yices-smt2 not found in PATH; install yices or add its directory to PATH" err
[[ $(wc -l < err) == 1 ]]
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
# The default frontend diagnoses strict RTL once, without running standalone slang.
rtl="$root/tests/cases/rtl-mode.salt"
rejected_rtl() {
    local task=$1 diagnostic=$2
    CRISP_SLANG="$work/no-slang" run 2 rtl-mode "$task"
    has 'rtl-mode strict, frontend slang'
    [[ $(grep -Fc "$diagnostic" err) == 1 ]]
    if grep -Eq '  (proved|passed|refuted|unknown)  ' out; then
        cat out err >&2
        echo "rtl-mode $task: the strict check did not stop the task" >&2
        exit 1
    fi
    has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
}
rejected_rtl before "rtl-before.sv:3:30: error: identifier 'q' used before its declaration"
rejected_rtl enum 'rtl-enum.sv:3:39: error: expression width of 4 does not exactly match declared enum type width of 3'
rejected_rtl initial "rtl-initial.sv:8:30: error: variable 'mem' driven by always_ff procedure cannot be written to"
# slang-strict promotes the standalone tool's finish-number warning to an error.
rejected_rtl fatal 'rtl-fatal.sv:4:52: error: finish argument must have value of 0, 1, or 2 [-Wfinish-num]'
for case in 'before use_before_declaration.p_follows' 'enum enum_width.p_known' 'initial initial_and_always_ff.p_written'; do
    read -r task name <<< "$case"
    run 0 rtl-mode "${task}_relaxed"
    has 'rtl-mode relaxed'
    has "$name  passed"
done
run 0 rtl-mode legal
has 'rtl-mode strict, frontend native'
has 'legal.p_follows  passed'
has 'legal.p_known  passed'
[[ ! -s err ]]
# A strict and a relaxed task in one run.
run 2 rtl-mode before before_relaxed
has "rtl-before.sv:3:30: error: identifier 'q' used before its declaration" err
has 'use_before_declaration.p_follows  passed'
has '2 tasks, 0 proved, 1 passed, 0 refuted, 0 unknown'
# Without standalone slang, strict native stops and the default task still runs.
status=0
CRISP_SLANG="$work/no-slang" timeout 11 "$root/build/crisp" "$rtl" legal before_relaxed >out 2>err || status=$?
[[ $status == 2 ]]
has "crisp: $rtl:31: rtl-mode strict: slang not found at $work/no-slang. Run 'make' (or 'make slang') or set CRISP_SLANG" err
[[ $(wc -l < err) == 1 ]]
has 'use_before_declaration.p_follows  passed'
has '2 tasks, 0 proved, 1 passed, 0 refuted, 0 unknown'
# Spec 23 section 8: a compile-time out-of-range read. Under strict, slang reports
# it first; with a slang that accepts the design, EBMC's range-oob stops the task.
# Under relaxed the bit reads as x, the same as writing x explicitly.
oob="$root/tests/cases/rtl-oob.salt"
no_verdict() {
    if grep -Eq '  (proved|passed|refuted|unknown)  ' out; then
        cat out err >&2
        echo "rtl-oob $1: the task was solved" >&2
        exit 1
    fi
    has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
}
for task in strict native_strict; do
    run 2 rtl-oob "$task"
    has "rtl-oob.sv:4:22: error: cannot select range of [3:1] from 'logic[2:0]' [-Wrange-oob]" err
    no_verdict "$task"
done
[[ $(head -n 1 err) == "crisp: $oob:26: strict RTL check failed (slang); write rtl-mode relaxed to skip it" ]]
printf '#!/bin/sh\nexit 0\n' > accept-slang
chmod +x accept-slang
status=0
CRISP_SLANG="$work/accept-slang" timeout 11 "$root/build/crisp" "$oob" native_strict >out 2>err || status=$?
[[ $status == 2 ]]
[[ $(head -n 1 err) == "crisp: $oob:26: constant out-of-range read (EBMC range-oob); write rtl-mode relaxed to read the extra bits as x" ]]
has 'range-oob: constant packed read [3:1] is outside declared range [2:0]' err
no_verdict native_strict
run 1 rtl-oob relaxed
has 'rtl-mode relaxed'
has 'oob.p_high_zero  refuted'
run 1 rtl-oob explicit_x
has 'oob_x.p_high_zero  refuted'
run 1 rtl-oob relaxed_veval
has 'oob.p_high_zero  refuted'
# A part-select wider than its vector is an error under strict only. Under relaxed
# the bits outside read as x, and a reset of one part of a register leaves the others.
run 2 rtl-parts strict
has "rtl-parts.sv:4:28: error: cannot select range of 4 elements from 'logic[1:0]' [-Wrange-width-oob]" err
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
run 1 rtl-parts relaxed
for name in inside reset store; do
    has "parts.p_$name  passed"
done
has 'parts.p_outside  refuted'
has 'parts.p_free  refuted'
# A property that slang cannot lower sends the design to native EBMC only for a task that checks it. Native reads
# the asynchronous reset as a synchronous one, so the other tasks keep the reset that holds in its own cycle.
run 0 gap-unchecked named
has 'main.l.now  passed'
run 1 gap-unchecked gap
has 'main.other  refuted'
run 0 gap-unchecked goal
has 'obligation close  proved  kind depth 1'
has 'main.l.now  proved (composed)'
# Native EBMC lowers a part-select index of an array element to value and unknown bits, and widens the value in the
# signed or unsigned type of the index. The counterexample counts from the reset to element 5 of the bank.
mkdir -p part-runs
for task in kind bmc pdr fallback; do
    CRISP_DUMP_DIR=$work/part-runs run 1 part-select-index "$task"
    verdict=proved
    if [[ $task == bmc || $task == fallback ]]; then verdict=passed; fi
    for name in head wrap slot; do has "  part_select_index.p_$name  $verdict  "; done
    has '  part_select_index.p_bug  refuted  '
    wave=crisp-out/part-select-index_$task/part_select_index.p_bug.vcd
    valid_vcd "$wave"
    awk '
        /^#/ {step = substr($0, 2)}
        /^[01]part_select_index\.rst$/ {rst = substr($0, 1, 1)}
        $2 == "part_select_index.row" {row = $1}
        $2 == "part_select_index.head" {head = $1}
        END {exit !(step == 6 && rst == 0 && row == "b101" && head == "b0101")}
    ' "$wave"
done
# The last task asks for slang, which does not lower the capture after an unbounded repetition.
has '  part_select_index.later  passed  '
grep -q 'unbounded or invalid repetition .*; using --frontend ebmc for this design$' part-runs/*
# Spec 21. The original verdict and the antecedent diagnostic are independent.
for mode in bounded word bit induction pdr bdd auto; do
    run 0 vacuity "$mode"
    case "$mode" in
        bounded|word|bit) success=passed; state='not triggered within 3' ;;
        *) success=proved; state='never triggered' ;;
    esac
    for name in never disabled assumed_out bool_dead; do
        has_vacuity "vacuity.basic_$name" "$success" "$state"
    done
    has_vacuity vacuity.basic_constant_false "$success" 'never triggered'
    has_vacuity vacuity.basic_ordinary "$success" unchecked
    for name in live bool_live; do has_vacuity "vacuity.basic_$name" "$success" triggered; done
    if [[ $mode == bounded || $mode == word ]]; then
        has_vacuity vacuity.next_dead passed 'not triggered within 3'
        has_vacuity vacuity.next_live passed triggered
        has_vacuity vacuity.chained passed triggered
        has '1 task, 0 proved, 11 passed, 0 refuted, 0 unknown; vacuity: 4 triggered, 5 not triggered, 1 never triggered, 1 unchecked'
    fi
done
run 0 vacuity late3
has_vacuity vacuity.late passed 'not triggered within 3'
run 0 vacuity late8
has_vacuity vacuity.late passed triggered
run 0 vacuity late_pdr
has_vacuity vacuity.late proved triggered
run 0 vacuity pdr30
has_vacuity sampled.after30 proved triggered
run 1 vacuity refute
has_vacuity vacuity.wrong refuted triggered
valid_vcd crisp-out/vacuity_refute/vacuity.wrong.vcd
run 0 vacuity sequence
has_vacuity vacuity.double_reset passed 'not triggered within 3'
has_vacuity vacuity.last_sample passed triggered
for mode in local also_top; do
    run 0 vacuity-local "$mode"
    for name in overlap next_cycle boolean_arrow captured; do
        has_vacuity "guarded_top.child.$name" passed 'not triggered within 3'
    done
    journal=$(progress_file)
    grep -Fxq $'local\tguarded_top.child.overlap\tguarded_top.child\tpassed\tpassed in guarded_top.child (veval), bmc depth 3\tunchecked' "$journal"
done

# A property the slang frontend marks unsupported keeps that status. With veval off, the whole-design bounded check
# with a vacuity probe (boolean_arrow) once encoded the placeholder of an unsupported property and stopped on an EBMC
# precondition (word level: instantiate_word_level.cpp:263; bit level: prop_conv_solver.cpp:192), losing every verdict.
cat > slang-unsupported.sv <<'SV'
module guarded_child(input bit clk, blocked, value);
    boolean_arrow: assert property (@(posedge clk) (blocked -> value));
    overlap: assert property (@(posedge clk) blocked |-> value);
    unbounded_delay: assert property (@(posedge clk) blocked |-> value ##[1:$] value);
endmodule

module guarded_top(input bit clk, req, value);
    idle: assume property (@(posedge clk) !req);
    guarded_child child(.clk(clk), .blocked(req), .value(value));
endmodule
SV
for veval in off on bit; do
    level=$([[ $veval == bit ]] && echo bit || echo auto)
    sed -e "s@^vacuity-local.sv\$@slang-unsupported.sv@" -e "s/^mode bmc\$/mode bmc\nfrontend slang\nlevel $level/" \
        -e "s/^also_top: veval on\$/also_top: veval ${veval/bit/off}/" "$root/tests/cases/vacuity-local.salt" > slang-unsupported.salt
    status=0
    timeout 11 "$root/build/crisp" slang-unsupported.salt also_top >out 2>err || status=$?
    if [[ $status != 2 ]] || grep -Eq 'Invariant check failed|Reason: (Precondition|Unreachable)' out err; then
        cat out err >&2; echo "slang-unsupported veval $veval: exit $status" >&2; exit 1
    fi
    for name in boolean_arrow overlap; do has "guarded_top.child.$name  passed"; done
    grep -Eq '^  guarded_top\.child\.unbounded_delay  unknown .*UNSUPPORTED' out || { cat out >&2; echo "missing: unbounded_delay unsupported" >&2; exit 1; }
done

# A sampled value one tick back on 4-state logic reads X in the first cycle. Under [design] reset, disable iff (<reset>)
# disables the attempt that starts there and slang lowers the call. Any other first attempt keeps its UNSUPPORTED.
run 2 sample-reset high
for name in stable changed rose fell past; do has "  sample_reset.p_$name  proved  "; done
has '  sample_reset.p_bug  refuted  '
[[ $(grep -Ec '^  sample_reset\.p_(depth|other|always)  unknown  .*UNSUPPORTED: non-two-state sample' out) == 3 ]]
run 1 sample-reset low
has '  sample_reset_n.p_stable  proved  '
has '  sample_reset_n.p_bug  refuted  '
# No reset, or one whose active level leaves the disable condition false.
for task in free wrong; do
    run 2 sample-reset "$task"
    [[ $(grep -Ec '^  sample_reset\.p_[a-z]*  unknown  .*UNSUPPORTED: non-two-state sample' out) == 9 ]]
done
# Reset bindings are per instance, including a monitor bound below the top.
run 2 sample-reset tree
has '  reset_tree.u_mid.u_leaf.p_stable  proved  '
has '  reset_tree.u_mid.u_leaf.p_bug  refuted  '
has '  reset_tree.u_mid.mon.p_port  proved  '
has '  reset_tree.top_mon.p_port  proved  '
run 2 sample-reset tree_n
has '  reset_tree_n.u_mid.u_leaf.p_stable  proved  '
has '  reset_tree_n.u_mid.u_leaf.p_bug  refuted  '
has '  reset_tree_n.inverted.p_port  proved  '
for child in wrong internal mixed; do
    grep -E "^  reset_tree_n\.$child\.p_port  unknown  .*UNSUPPORTED: non-two-state sample" out >/dev/null
done
# Freeing either end of the binding would invalidate the first-frame proof.
for port in u_leaf.d u_leaf.rst rst mon.rst; do
    cat >tree.salt <<EOF
[files]
$root/tests/cases/sample-reset.sv
[design]
top reset_tree
clock clk
reset rst high
[options]
mode compose
frontend slang
goal reset_tree.u_mid.u_leaf.p_stable
[obligation check]
mode kind
depth 4
cut u_mid.$port
property reset_tree.u_mid.u_leaf.p_stable
EOF
    status=0
    timeout 11 "$root/build/crisp" tree.salt >out 2>err || status=$?
    if [[ $port == u_leaf.d ]]; then
        [[ $status == 0 ]]
        has 'reset_tree.u_mid.u_leaf.p_stable  proved (composed)'
    else
        [[ $status == 2 ]]
        has 'is a protected clock or reset'
    fi
done
# The obligations of a composed proof get the reset after their cut.
run 0 sample-reset-compose masked
has '  obligation past  proved  kind depth 4'
has '  obligation close  proved  kind depth 4'
has '    cut  sample_reset.w:8 net'
has '  sample_reset.p_stable  proved (composed)  '
run 2 sample-reset-compose free
has 'slang frontend: unsupported non-two-state sample' err
has '  sample_reset.p_stable  unknown  '
# So does a local check of veval, in a resident session and in a check of its own.
for side in resident off; do
    if [[ $side == off ]]; then CRISP_RESIDENT=off run 0 sample-reset local; else run 0 sample-reset local; fi
    has '  sample_reset_top.u.p_port  proved  '
    has 'proved in sample_reset_top.u (veval)'
done
run 3 sample-reset local_free
has '  sample_reset_top.u.p_port  unknown  '
has 'UNSUPPORTED: non-two-state sample'

# One assertion that BMC cannot decide does not take the verdicts of the others.
run 2 abort
has 'abort_top.p_zero  passed'
grep -Eq '^  abort_top\.p_live  unknown .*UNSUPPORTED: variable completion under assertion abort' out

# Inject an error or a timeout after the primary assertion has passed.
mkdir -p vacuity-solver
export REAL_YICES=$(command -v yices-smt2) VACUITY_MARKER="$work/vacuity-called"
cat > vacuity-solver/yices-smt2 <<'SOLVER'
#!/usr/bin/env bash
case "$PWD" in
    */veval/check*/vacuity/tmp.*)
        if [[ -n ${LOCAL_PRIMARY_PROGRESS:-} && ! -e $VACUITY_MARKER ]]; then
            awk -F '\t' '$1 == "local" && $4 == "passed" {print $2}' \
                "$LOCAL_PRIMARY_PROGRESS"/progress-*.tsv > "$VACUITY_MARKER"
        else
            touch "$VACUITY_MARKER"
        fi
        ;;
    */veval/check*/tmp.*) exec "$REAL_YICES" "$@" ;;
    *) if [[ ! -f $VACUITY_MARKER ]]; then
           touch "$VACUITY_MARKER"
           exec "$REAL_YICES" "$@"
       fi ;;
esac
if [[ $VACUITY_FAULT == timeout ]]; then sleep 8; fi
exit 1
SOLVER
chmod +x vacuity-solver/yices-smt2
printf '[files]\n%s\n[design]\ntop vacuity\nreset rst high\n[options]\nmode bmc\nlevel word\ndepth 3\nproperties vacuity.late\n[resource]\ntimeout 2\n' \
    "$root/tests/cases/vacuity.sv" > vacuity-fault.salt
for fault in error timeout; do
    rm -f "$VACUITY_MARKER"
    VACUITY_FAULT=$fault PATH="$work/vacuity-solver:$PATH" timeout 11 \
        "$root/build/crisp" vacuity-fault.salt >out 2>err
    has_vacuity vacuity.late passed unchecked
    [[ $(wc -l < "$(progress_file)") == 2 ]]
done

# Check ordering at the first auxiliary call. The top-level fixture above
# already exercises deadline expiry.
for mode in only on; do
    task="local-fault-$mode"
    sed -e 's@/vacuity.sv$@/vacuity-local.sv@' -e 's/top vacuity/top guarded_top/' \
        -e '/reset rst high/d' -e "s/properties vacuity.late/veval $mode/" \
        -e '/^\[resource\]$/,$d' vacuity-fault.salt > "$task.salt"
    rm -f "$VACUITY_MARKER"
    VACUITY_FAULT=error LOCAL_PRIMARY_PROGRESS="$work/crisp-out/$task" \
        PATH="$work/vacuity-solver:$PATH" timeout 11 "$root/build/crisp" "$task.salt" >out 2>err
    [[ -f $VACUITY_MARKER && $(wc -l < "$VACUITY_MARKER") == 4 ]]
    for name in overlap next_cycle boolean_arrow captured; do
        grep -Fxq "guarded_top.child.$name" "$VACUITY_MARKER"
        has_vacuity "guarded_top.child.$name" passed unchecked
    done
    has '1 task, 0 proved, 4 passed, 0 refuted, 0 unknown; vacuity: 0 triggered, 0 not triggered, 0 never triggered, 4 unchecked'
done

# A complete match at the end of a finite prefix does not need an extension.
for mode in kind pdr; do
    run 0 vacuity-tail1 "$mode"
    has_vacuity tail.match_trip proved triggered
    run 0 vacuity-tail1 "open_$mode"
    has_vacuity tail.match_trip proved triggered
done
run 0 vacuity-tail1 bounded
has_vacuity tail.match_trip passed triggered
has 'bmc depth 10'

# Share the finite unwind with the antecedent of match_trip. The original
# assertion still needs EBMC's strict certificate whether checked alone or
# in that same batch. Repeat with the equivalent RTL monitor.
for level in word bit; do
    for monitor in '' 'define RTL_MONITOR'; do
        for alarm in '' 'define ALLOW_ALARM'; do
            cat > mixed.salt <<SALT
[tasks]
solo
mixed
[files]
$root/tests/cases/vacuity-tail1.sv
[design]
top tail
$monitor
$alarm
[options]
mode bmc
depth 10
level $level
properties tail.ordinary
mixed: properties tail.match_trip
SALT
            for batch in solo mixed; do
                status=0
                timeout 11 "$root/build/crisp" mixed.salt "$batch" >out 2>err || status=$?
                if [[ -n $alarm ]]; then
                    [[ $status == 1 ]]; has 'tail.ordinary  refuted'
                else
                    [[ $status == 3 ]]; has 'tail.ordinary  unknown'
                fi
                if [[ $batch == mixed ]]; then has 'tail.match_trip  passed'; fi
            done
        done
    done
done

# The finite prefix can match trip before the later obligation is due.
for mode in kind pdr; do
    run 0 vacuity-shallow "closed_$mode"
    has_vacuity shallow.outstanding proved triggered
    run 0 vacuity-shallow "open_$mode"
    has_vacuity shallow.outstanding proved triggered
done
run 0 vacuity-shallow finite
has_vacuity shallow.outstanding passed triggered

# A four-cycle witness classifies early. At cycle 30 the same design still
# needs the unbounded auxiliary query.
run 0 vacuity-shallow multi
has '1 task, 3 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 2 triggered, 0 not triggered, 1 never triggered, 0 unchecked'
has_vacuity shallow.early proved triggered
has_vacuity shallow.late proved triggered
has_vacuity shallow.excluded proved 'never triggered'
run 0 vacuity-shallow pdr30
has_vacuity shallow.late proved triggered
run 0 vacuity-shallow bounded4
has_vacuity shallow.late passed 'not triggered within 4'
for mode in kind pdr; do
    run 0 vacuity-shallow "long_$mode"
    has_vacuity longloop.hit proved triggered
done

run 0 vacuity-total open
has_vacuity total.early proved triggered
has_vacuity total.never proved 'never triggered'
run 0 vacuity-total locked
has_vacuity total.early proved 'never triggered'
has_vacuity total.never proved 'never triggered'

# kind uses its native solver. The shallow witness search uses Yices.
# Let Yices answer the first shallow query, then hang the second. In the second
# run also break the fallback to distinguish a retained SAT hit from a recheck.
mkdir shallow-tools
export REAL_SPOT=$(command -v ltl2tgba) SHALLOW_MARKER="$work/shallow"
cat > shallow-tools/yices-smt2 <<'SOLVER'
#!/usr/bin/env bash
if [[ $FALLBACK == window ]]; then touch "$SHALLOW_MARKER.first"; exec "$REAL_YICES" "$@"; fi
if [[ $FALLBACK == unsupported && $PPID == "$(cat "$SHALLOW_MARKER.primary")" ]]; then
    exec "$REAL_YICES" "$@"
fi
if [[ -e $SHALLOW_MARKER.stalled ]]; then exec "$REAL_YICES" "$@"; fi
if [[ -e $SHALLOW_MARKER.first ]]; then
    echo "$$" > "$SHALLOW_MARKER.stalled"
    exec sleep 15
fi
touch "$SHALLOW_MARKER.first"
exec "$REAL_YICES" "$@"
SOLVER
cat > shallow-tools/ltl2tgba <<'SPOT'
#!/usr/bin/env bash
if [[ $FALLBACK == window && -e $SHALLOW_MARKER.first ]]; then exit 1; fi
if [[ $FALLBACK == unsupported ]]; then
    if [[ ! -e $SHALLOW_MARKER.primary ]]; then echo "$PPID" > "$SHALLOW_MARKER.primary"; fi
    if [[ $PPID != "$(cat "$SHALLOW_MARKER.primary")" ]]; then
        touch "$SHALLOW_MARKER.unsupported"
        exit 1
    fi
fi
if [[ -e $SHALLOW_MARKER.stalled && $FALLBACK == error ]]; then exit 1; fi
if [[ -e $SHALLOW_MARKER.stalled && $FALLBACK == timeout ]]; then
    # The parent announced this run's TSV before starting the worker.
    base=${SHALLOW_MARKER%/*}
    journal=$(sed -n 's/^  progress  //p' "$base/out")
    cp "$base/$journal" "$SHALLOW_MARKER.inflight"
    exec sleep 15
fi
exec "$REAL_SPOT" "$@"
SPOT
chmod +x shallow-tools/{ltl2tgba,yices-smt2}
for fallback in normal error timeout unsupported; do
    rm -f "$SHALLOW_MARKER".{first,stalled,primary,unsupported,inflight}
    FALLBACK=$fallback PATH="$work/shallow-tools:$PATH" run 0 vacuity-shallow multi
    if [[ $fallback == unsupported ]]; then
        [[ -e $SHALLOW_MARKER.unsupported && ! -e $SHALLOW_MARKER.first ]]
    else
        [[ -s $SHALLOW_MARKER.stalled && ! -e /proc/$(cat "$SHALLOW_MARKER.stalled")/exe ]]
    fi
    has_vacuity shallow.early proved triggered
    if [[ $fallback == normal || $fallback == unsupported ]]; then
        has_vacuity shallow.late proved triggered
        has_vacuity shallow.excluded proved 'never triggered'
    else
        has_vacuity shallow.late proved unchecked
        has_vacuity shallow.excluded proved unchecked
        has '1 task, 3 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 1 triggered, 0 not triggered, 0 never triggered, 2 unchecked'
    fi
    if [[ $fallback == timeout ]]; then
        [[ $(wc -l < "$SHALLOW_MARKER.inflight") == 1 ]]
        [[ $(wc -l < "$(progress_file)") == 4 ]]
    fi
done

# The finite shallow query cannot see a match that starts after its bound.
rm -f "$SHALLOW_MARKER.first"
FALLBACK=window PATH="$work/shallow-tools:$PATH" run 0 vacuity-shallow window
has_vacuity periodic.on_time proved triggered
has_vacuity periodic.later proved unchecked

# Spec 25: veval lowers the assertions; Crisp's EBMC checks each landing.
run 0 veval assumed
has 'assumed_top.u_child.p_child  proved'
has 'proved in assumed_top.u_child (veval)'
# Without the parent's assumption the same landing has a local counterexample.
run 3 veval unassumed
wave=crisp-out/veval_unassumed/veval/assumed_top.u_child.p_child/assumed_top.u_child.vcd
has "assumed_top.u_child.p_child  unknown"
has "local counterexample in assumed_top.u_child $wave"
valid_vcd "$wave"
# Private generated specs must survive a failing filesystem-wide flush, and
# a failed fsync of their own data must still abort lowering.
if command -v strace >/dev/null && strace -qq -o /dev/null -e inject=syncfs:error=EIO true 2>/dev/null; then
    for call in syncfs fsync; do
        status=0
        timeout 11 strace -f -qq -e trace=syncfs,fsync -o "$work/$call.trace" -e "inject=$call:error=EIO" \
            "$root/build/crisp" "$root/tests/cases/veval.salt" unassumed >out 2>err || status=$?
        if [[ $call == syncfs ]]; then
            [[ $status == 3 ]]
            has 'local counterexample in assumed_top.u_child'
        else
            [[ $status == 2 ]]
            has 'flush output' err
        fi
    done
fi
run 0 veval assumed_bmc
has 'assumed_top.u_child.p_child  passed'
has 'passed in assumed_top.u_child (veval), bmc depth 5'
# A local counterexample the parent never allows: unknown with veval only,
# proved by the whole design with veval on.
run 3 veval spurious_only
has 'even_top.u_child.p_even  unknown'
valid_vcd crisp-out/veval_spurious_only/veval/even_top.u_child.p_even/even_top.u_child.vcd
run 0 veval spurious_on
has 'even_top.u_child.p_even  proved'
if grep -Fq '(veval)' out; then
    cat out err >&2
    echo 'veval on: the whole design should decide p_even' >&2
    exit 1
fi
run 1 veval bug_on
has 'bug_top.u_child.p_small  refuted  '
has 'crisp-out/veval_bug_on/bug_top.u_child.p_small.vcd'
valid_vcd crisp-out/veval_bug_on/bug_top.u_child.p_small.vcd
# The leaf has a counterexample; one level up the property holds.
run 0 veval up
has 'proved in up_top.u_mid (veval)'
run 3 veval missing
has 'checked without assumption missing_top.sum_small (arrives partial)'
grep '^local' "$(progress_file)" | grep -Fq 'checked without assumption missing_top.sum_small (arrives partial)'
run 0 veval selected
has 'two_top.u_child.p_one  proved'
[[ $(grep -c '^  two_top\.' out) == 1 ]]
run 2 veval clocks
has 'crisp: veval could not lower the design' err
has 'more than one clock (two_clocks.clk_a, two_clocks.clk_b)' err
run 2 veval unreadable
has 'crisp: veval could not lower the design' err
has 'veval-unreadable.sv:3:10: error: expected a declaration name' err
# A struct port read field by field: the product keeps the port's type.
run 0 veval struct
has 'proved in struct_top.u_child (veval)'
# A compact helper has an unpacked array input. A second property whose
# helper cannot be written must leave the first local check usable.
run 0 veval array_function
has 'passed in array_function_top.u_child (veval), bmc depth 2'
run 3 veval array_function_unprintable
has 'passed in array_function_top.u_child (veval), bmc depth 2'
has 'array_function_top.p_update  unknown'
has 'veval: veval cannot encode it:'
# veval's local environment (spec 25, 2.4): an observed internal register,
# a reset asserted at the initial instant, and a clamp on an input.
run 0 veval observe
has 'proved in observe_top.u_child (veval)'
# A child whose variable the parent drives has no local check: alone, it would pass.
run 3 veval outside
has 'outside_top.p_held  unknown'
has 'veval: no landing'
# A label that the wrapper cannot use must not cost the instance its checks.
run 0 veval labels
[[ $(grep -c 'proved in label_top.u_child (veval)' out) == 2 ]]
run 0 veval reset
has 'proved in reset_top.u_child (veval)'
run 0 veval clamp
has 'proved in clamp_top.u_child (veval)'
# Spec 52: the local checks of one landing share a resident EBMC session (one
# hardware key, one clamp), with the lines, journal and VCD of the per-check path.
for side in resident off; do
    if [[ $side == off ]]; then CRISP_RESIDENT=off run 3 veval resident; else run 3 veval resident; fi
    sed -e '/^  progress  /d' -e 's/  [0-9.]* s  /  /' out > "$side.out"
    cp "$(progress_file)" "$side.tsv"
    sed '/^\$date$/,/^\$end$/d' crisp-out/veval_resident/veval/*/*.vcd > "$side.vcd" # EBMC dates each VCD
done
has 'resident_top.u_child.p_bound  proved' resident.out
has 'local counterexample in resident_top.u_child' resident.out
grep -Eq 'p_full  proved .*  triggered$' resident.out
[[ -s resident.vcd ]]
cmp resident.out off.out && cmp resident.tsv off.tsv && cmp resident.vcd off.vcd
# [design] reset (spec 25, 2.4.5) resets the landing's input on the same net.
run 0 veval salt_reset
has 'proved in reset_top.u_child (veval)'
run 0 veval reset_agree
has 'reset_top.u_child.p_small  proved'
journal=$(progress_file)
grep -Fxq $'local\treset_top.u_child.p_small\treset_top.u_child\tproved\tproved in reset_top.u_child (veval)\tunchecked' "$journal"
grep -Fxq $'final\treset_top.u_child.p_small\t\tproved\tproved in reset_top.u_child (veval)\tunchecked' "$journal"
run 3 veval reset_conflict
has 'reset_top.u_child.p_small  unknown'
reason='veval: reset_top.u_child: no local conclusion, Crisp cannot state its two different resets (rst and rst)'
has "$reason"
journal=$(progress_file)
[[ $(wc -l < "$journal") == 2 ]]
grep -Fxq $'final\treset_top.u_child.p_small\t\tunknown\t'"$reason"$'\tunchecked' "$journal"
# The local check once took reset to stay low after the initial state, and proved p_never.
run 1 veval reset_again_off
has 'again_top.p_never  refuted'
run 3 veval reset_again
has 'local counterexample in again_top.u_child'
run 3 veval reset_label
has 'label_reset_top.reset_contract_q  unknown'
has 'label_reset_top.p_known  proved'
# A local check samples on the clock of the properties, at whatever port it arrives, and counts cycles.
run 0 veval clock_named
has 'proved in named_clock_top.u_child (veval)'
run 0 veval clock_none
has 'proved in no_clock_top.u_child (veval)'
run 1 veval clock_gated_off
run 3 veval clock_gated
has 'gated_clock_top.p_toggles  unknown'
run 1 veval clock_slots_off
run 3 veval clock_slots
has 'two_ports_top.p_below  unknown'
run 3 veval clock_default
has 'default_clock_top.p_same  proved'
has 'default_clock_top.p_other  unknown'
run 0 veval delay
[[ $(grep -c '^  delay_top\.p_[a-z]*  passed .*passed in delay_top\.u_child (veval), bmc depth 5' out) == 5 ]]
run 3 veval no_reset
has 'local counterexample in reset_top.u_child'
run 0 veval aliases
for property in alias_top.p_parent alias_top.u_mid.u_leaf.p_small; do
    has $'local\t'"$property"$'\talias_top.u_mid.u_leaf\tproved\t' "$(progress_file)"
done
run 3 veval aliases_no_reset
has '1 task, 0 proved, 0 passed, 0 refuted, 2 unknown'
[[ $(grep -c 'local counterexample in alias_top.u_mid.u_leaf ' out) == 2 ]]
run 0 veval unconnected
has 'proved in unreset_top.u_child (veval); checked without reset: no input of unreset_top.u_child is connected to rst'
# Body parameters are local (1800-2017 6.20.1): the local spec passes W only, which slang accepts.
# The other overrides stay, so the two mutants keep their local counterexamples.
for task in localparam localparam_native; do
    run 3 veval "$task"
    has 'localparam_top.u_child.p_child  proved'
    [[ $(grep -Ec 'p_(inv|type)  unknown .*local counterexample in localparam_top\.u_child ' out) == 2 ]]
done
# disable iff (rst_ni !== '0) is an ordinary predicate; X and Z matter elsewhere.
for task in disable disable_native; do
    run 3 veval "$task"
    [[ $(grep -c 'p_[a-z]*  proved .*proved in disable_top\.u_child (veval)' out) == 4 ]]
    [[ $(grep -c 'p_wrong  unknown .*local counterexample in disable_top\.u_child ' out) == 1 ]]
    [[ $(grep -c 'x_[a-z]*  unknown .*XZ-CONSTRUCT' out) == 2 ]]
done
run 3 veval sampled
has 'sampled_top.p_ok  proved'
has 'sampled_top.p_wrong  unknown'
has 'veval: local counterexample in sampled_top.u_child '
# $rose lowers to a bit-0 select: the local spec reads a scalar as itself and keeps v[0] on a vector. On slang, a sampled
# value in a module with an instance is not supported yet: p_rose may be proved or unknown as UNSUPPORTED, nothing else.
for task in rose_native rose_vector_native; do
    run 0 veval "$task"
    [[ $(grep -c '^  rose_top\.p_[a-z]*  proved .*proved in rose_top\.u_child (veval)' out) == 2 ]]
done
for task in rose rose_vector; do
    timeout 11 "$root/build/crisp" "$root/tests/cases/veval.salt" "$task" >out 2>err || :
    [[ $(grep -c '^  rose_top\.p_plain  proved .*proved in rose_top\.u_child (veval)' out) == 1 ]]
    # Allow-list: proved/passed, or unknown with UNSUPPORTED. A refutation, another unknown, or a failed local run fails.
    [[ $(grep -c '^  rose_top\.p_rose  ' out) == 1 ]]
    [[ $(grep -Ec '^  rose_top\.p_rose  (proved|passed)  |^  rose_top\.p_rose  unknown  .*UNSUPPORTED' out) == 1 ]]
    [[ $(grep -c '^  rose_top\.p_rose  .*EBMC failed' out) == 0 ]]
    [[ $(cat out err | grep -c 'cannot be indexed') == 0 ]]
done
# An assertion that neither the local checks nor the whole design decided in time is still reported.
run 3 veval unfinished
has 'passed in unfinished_top.u_child (veval), bmc depth 2'
has 'unfinished_top.p_hard  unknown'
has '1 task, 0 proved, 1 passed, 0 refuted, 1 unknown'
run 0 veval cover
has '1 task, 1 proved, 0 passed, 0 refuted, 0 unknown'
# A landing whose EBMC run fails reports EBMC's error line, not its caret line, and relays the whole log to stderr.
run 3 veval drivers
has "drivers_top.u_child.p_child  unknown"
has "drivers_top.u_child: no local conclusion (EBMC failed: "
has "error: variable 'v' driven by always_comb procedure cannot be written to by any other process"
has 'crisp: EBMC failed for drivers_top.u_child:' err
[[ $(grep -c 'cannot be written to by any other process' err) == 1 ]]
# Strict lowering must stop before checking a product of the native fallback.
run 2 veval drivers_strict
has 'rtl-mode strict: Slang rejected the design' err
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
# veval itself needs no ltl2tgba on PATH.
mkdir -p no-spot
status=0
timeout 11 env PATH="$work/no-spot" "$root/build/crisp" "$root/tests/cases/veval.salt" assumed_bmc >out 2>err || status=$?
[[ $status == 0 ]]
has 'passed in assumed_top.u_child (veval), bmc depth 5'
# The direct engine reports its dependency before starting a check.
status=0
timeout 11 env PATH="$work/no-spot" "$root/build/crisp" "$root/tests/cases/buechi.salt" pdr >out 2>err || status=$?
[[ $status == 2 ]]
has '[options] mode pdr: ltl2tgba not found in PATH' err
# A bmc task with a temporal assumption needs Spot for certification and
# vacuity as well. It stops before any check instead of an unknown verdict.
mkdir -p yices-only
printf '#!/bin/sh\nPATH=%q exec %q "$@"\n' "$PATH" "$(command -v yices-smt2)" > yices-only/yices-smt2
chmod +x yices-only/yices-smt2
status=0
timeout 11 env PATH="$work/yices-only" "$root/build/crisp" "$root/tests/cases/terminal-obligation.salt" \
    one_locked_word_bmc >out 2>err || status=$?
[[ $status == 2 ]]
bmc_line=$(grep -nx 'one_locked_word_bmc: mode bmc' "$root/tests/cases/terminal-obligation.salt" | cut -d: -f1)
has "crisp: $root/tests/cases/terminal-obligation.salt:$bmc_line: [options] mode bmc: ltl2tgba not found in PATH; the temporal assumption tail.future needs it; install Spot (https://spot.lre.epita.fr/install.html) or add its bin directory to PATH" err
[[ $(wc -l < err) == 1 ]]
has '1 task, 0 proved, 0 passed, 0 refuted, 0 unknown'
# Without a veval line the task runs as before.
run 0 "$token" prove
if grep -Fq 'not connected' out; then
    cat out >&2
    exit 1
fi
# Spec 47: composed proofs. Obligations are reported in file order; the
# goal is proved only by a kind or pdr proof of exactly the goal whose use
# ancestors are all proved. It is never refuted.
compose_rows() {
    awk -F '\t' -v stage="$1" -v property="$2" -v instance="$3" -v status="$4" -v vacuity="${5:-}" '
        $1 == stage && $2 == property && $3 == instance && $4 == status && (vacuity == "" || $6 == vacuity) { found++ }
        END { exit found != 1 }
    ' "$(progress_file)" || { cat out err "$(progress_file)" >&2; echo "missing $1 row for $2 ($3)" >&2; exit 1; }
}
run 0 compose
has '  obligation same  proved  kind depth 1'
has '  obligation close  proved  kind depth 1'
has '  compose.p_goal  proved (composed)  '
has '1 task, 1 proved, 0 passed, 0 refuted, 0 unknown; vacuity: 1 triggered'
compose_rows obligation compose.p_same same proved
compose_rows obligation compose.p_goal close proved
compose_rows control compose.p_goal close unknown
compose_rows final compose.p_goal '' proved triggered
report=crisp-out/compose_proved/compose-report.md
# Control (a): close fails without the lemma; control (b): Spec 21 on the uncut design.
has '- (a) without `same`: unknown — lemma needed (unknown)' "$report"
has '- (b) goal vacuity on the uncut chip (Spec 21): triggered' "$report"
has '- close uses same' "$report"
has '  - used lemmas: `compose.p_same`' "$report"
has '| ① same-version rerun | Mechanical: one Crisp build ran every obligation with EBMC ' "$report"
has "| \`$root/tests/cases/compose.sv\` | $(sha256sum "$root/tests/cases/compose.sv" | cut -d' ' -f1) |" "$report"
if grep -Fiq 'design-internal' out "$report"; then
    echo 'compose: reported an assumption that the design does not have' >&2
    exit 1
fi
# An assumption in the design is not proved, so it is named.
run 0 compose-assume proof
has '  NOTE: relies on 1 design-internal assumption(s): compose_assume.u_cell.a_room'
report=crisp-out/compose-assume_proof/compose-report.md
has '**Relies on 1 design-internal assumption(s)**, which are not proved: `compose_assume.u_cell.a_room`' "$report"
assumed='`compose_assume.u_cell.a_room`, file '
[[ $(grep -Fc "  - design-internal assumption: $assumed" "$report") == 2 ]]
# Rule 2: a bmc pass of the goal does not count.
run 3 compose-bmc
has '  obligation close  passed  bmc depth 6'
has '  compose.p_goal  unknown  '
has 'obligation close is passed (mode bmc does not count; spec 47 rule 2)'
compose_rows final compose.p_goal '' unknown
# Rule 5: close proves a property other than the goal.
run 3 compose-other
has '  obligation close  proved  kind depth 1'
has 'no obligation proves the goal compose.p_goal'
# Rule 3: a cyclic use is an input error.
run 2 compose-cycle
cycle_line=$(grep -nx 'use first' "$root/tests/cases/compose-cycle.salt" | cut -d: -f1)
has "crisp: $root/tests/cases/compose-cycle.salt:$cycle_line: [obligation second] use cycle: first -> second -> first" err
[[ ! -s out && $(wc -l < err) == 1 ]]
# Section 6: a cut that frees a net the goal reads directly gives unknown,
# never proved or refuted.
# With EBMC E47, close is refuted on the cut model; the counterexample is
# obligation evidence only and the goal stays unknown (rule 5).
run 3 compose-cut
has '  compose.p_goal  unknown  '
has '--cutpoint b`' crisp-out/compose-cut/compose-report.md
has '  - cut patterns: `b`' crisp-out/compose-cut/compose-report.md
has '  obligation close  refuted  kind depth 6  '
has '    cut  compose.b:4 state'
has 'obligation close is refuted: '
has '  - resolved cuts (canonical:width kind): `compose.b:4 state`' crisp-out/compose-cut/compose-report.md
[[ -s crisp-out/compose-cut/obligations/close.vcd ]]
compose_rows obligation compose.p_goal close refuted
compose_rows final compose.p_goal '' unknown
# A pattern EBMC cannot apply is an input error with EBMC's message.
run 2 compose-cut-error
has '  obligation close  error  kind depth 1  cut: '
has 'no_such_net'
# Rule 4: a lemma supplied by two used obligations is assumed once; control (a)
# keeps it while the other obligation still supplies it.
mkdir -p dup-runs
CRISP_DUMP_DIR=$work/dup-runs run 0 compose-dup
# Three obligations and control (b). Each control (a) keeps the lemmas of close,
# which is then the same check, so close runs once.
[[ $(ls dup-runs | wc -l) == 4 ]]
has '  compose.p_goal  proved (composed)  '
has '  - used lemmas: `compose.p_same`' crisp-out/compose-dup/compose-report.md
has '- (a) without `same_kind`: proved — lemma not needed' crisp-out/compose-dup/compose-report.md
has '- (a) without `same_pdr`: proved — lemma not needed' crisp-out/compose-dup/compose-report.md
# Control (b) first searches without the lemmas; one that only they rule out
# is still reported.
run 0 compose-never
compose_rows final compose.p_never '' proved 'never triggered'
# Independent obligations run at the same time, up to [resource] thread.
run 3 compose-parallel two
if grep -Fq '(not run)' crisp-out/compose-parallel_two/compose-report.md; then
    echo 'compose-parallel two: the second obligation waited for the first' >&2
    exit 1
fi
run 3 compose-parallel one
[[ $(grep -Fc '(not run)' crisp-out/compose-parallel_one/compose-report.md) == 1 ]]
# Rule 7: for repeats an obligation over instances; control (a) reports a lemma
# that close does not need.
run 0 compose-for
has '  obligation cells  proved  pdr  2 instances'
compose_rows obligation compose_for.u0.p_cell cells/compose_for.u0 proved
compose_rows obligation compose_for.u1.p_cell cells/compose_for.u1 proved
has '  compose_for.p_top  proved (composed)  '
has '- (a) without `cells`: proved — lemma not needed' crisp-out/compose-for/compose-report.md
has '  - used lemmas: `compose_for.u0.p_cell`, `compose_for.u1.p_cell`' crisp-out/compose-for/compose-report.md
# Compose obligations and controls run with EBMC --coi-seed under kind and pdr
# and with --coi under bmc, shown in the report's EBMC options. Parity: each
# compose fixture gives the same verdict rows with --coi-seed, with plain --coi,
# and with no cone (CRISP_COMPOSE_COI=plain|off is a test-only switch).
run 0 compose
has ' --coi-seed ' crisp-out/compose_proved/compose-report.md
run 3 compose-bmc
has ' --coi-seed ' crisp-out/compose-bmc/compose-report.md
has ' --coi ' crisp-out/compose-bmc/compose-report.md
compose_verdicts() {
    cut -f1-4,6 "$(progress_file)" | sort
}
for fixture in compose:0 compose-bmc:3 compose-other:3 compose-cut:3 compose-dup:0 compose-for:0; do
    run "${fixture#*:}" "${fixture%:*}"
    compose_verdicts > verdicts-seed
    for cone in plain off; do
        CRISP_COMPOSE_COI=$cone run "${fixture#*:}" "${fixture%:*}"
        compose_verdicts > "verdicts-$cone"
        if ! cmp -s verdicts-seed "verdicts-$cone"; then
            diff verdicts-seed "verdicts-$cone" >&2
            echo "${fixture%:*}: verdicts differ between --coi-seed and CRISP_COMPOSE_COI=$cone" >&2
            exit 1
        fi
    done
done
CRISP_COMPOSE_COI=plain run 0 compose
if grep -Fq -- ' --coi-seed ' crisp-out/compose_proved/compose-report.md; then
    echo 'CRISP_COMPOSE_COI=plain still passed --coi-seed' >&2
    exit 1
fi
CRISP_COMPOSE_COI=off run 0 compose
if grep -Eq -- ' --coi(-seed)? ' crisp-out/compose_proved/compose-report.md; then
    echo 'CRISP_COMPOSE_COI=off still passed a cone option' >&2
    exit 1
fi

# mode pdr reduces the design to the cone of each property as well. Without the cone, this one times out.
mkdir -p cone-runs
CRISP_DUMP_DIR=$work/cone-runs run 1 pdr-cone
[[ $(grep -l '^options: .* --new-ic3 .*--coi-seed ' cone-runs/*) ]]
has_vacuity pdr_cone.p_credit proved triggered
has_vacuity pdr_cone.p_three refuted triggered
valid_vcd crisp-out/pdr-cone/pdr_cone.p_three.vcd
# Parity: the same rows with and without the cone, with assumptions, several properties,
# temporal properties, vacuity and veval's local checks.
for fixture in 1:counter:ic3 0:buechi:pdr 1:buechi:free_pdr 0:properties:pdr 1:reset-low:pdr 0:vacuity:pdr \
               0:vacuity-buechi:local_pdr 1:terminal-obligation:eight_allowed_pdr; do
    IFS=: read -r expected design task <<< "$fixture"
    for cone in seed plain off; do
        CRISP_COMPOSE_COI=$cone run "$expected" "$design" "$task"
        compose_verdicts > "verdicts-$cone"
        if ! cmp -s verdicts-seed "verdicts-$cone"; then
            diff verdicts-seed "verdicts-$cone" >&2
            echo "$design $task: verdicts differ between --coi-seed and CRISP_COMPOSE_COI=$cone" >&2
            exit 1
        fi
    done
done

# Only dead ends violate this property: no engine refutes it, and with certify on, no counterexample in the AIGER file does.
dead() {
    run 3 "$@"
    has '  main.p  unknown'
    if grep -E 'VERIFIED|REJECTED' out >&2; then exit 1; fi
}
for task in pdr kind bdd bmc; do dead dead "$task"; done
dead dead-compose plain

# certify on: without its tools the task does not start.
CRISP_VMC_CHECK=$work/none run 2 certify
has 'certify.salt:8: [options] certify on: vmc-check not found; set CRISP_VMC_CHECK or add its directory to PATH' err
# With them, the verified checker decides a certificate of each verdict. A wrong certificate, or none, is reported.
vmc_check=$(command -v "${CRISP_VMC_CHECK:-vmc-check}") || vmc_check=
cadical=$(command -v "${CRISP_CADICAL:-cadical}") || cadical=
if [[ -z $vmc_check || -z $cadical ]]; then
    echo 'tests/cases/run.sh: SKIPPED the certify on tests: set CRISP_VMC_CHECK and CRISP_CADICAL' >&2
else
    # A changed copy of the certificate in $cert, made by a command, must be rejected.
    tampered() {
        rm -rf tampered
        cp -r "$cert" tampered
        (cd tampered && eval "$1")
        if "$vmc_check" "${@:2}" >out 2>err; then
            cat out >&2
            echo "vmc-check accepted a certificate after: $1" >&2
            exit 1
        fi
        has REJECTED
    }
    run 1 certify verdicts
    has '  certificate  certify.p_low  VERIFIED UNSAFE  crisp-out/certify_verdicts/cert/certify.p_low'
    # A property that only an invariant proves: the one that new IC3 found.
    CRISP_ABC=$work/none run 1 certify verdicts
    cert=crisp-out/certify_verdicts/cert/certify.p_even
    has "  certificate  certify.p_even  VERIFIED SAFE  $cert"
    [[ -s $cert/step.lrat && ! -e $cert/proof/inv.aig ]]
    if command -v "${CRISP_ABC:-yosys-abc}" >/dev/null; then
        # Properties that k-induction leaves open, one with an obligation of its own for its equal nets.
        run 1 certify open
        [[ $(grep -c '  decided by its certificate  ' out) == 3 ]]
        has '  certificate  certify.p_even  VERIFIED SAFE'
        [[ -s crisp-out/certify_open/cert/certify.p_even/proof/inv.aig ]] # an invariant
        has '  certificate  certify.p_low  VERIFIED UNSAFE'
        has '  certificate  certify.p_twin  VERIFIED SAFE'
        [[ -s crisp-out/certify_open/cert/certify.p_twin/proof.equal/circuit.aig ]]
    fi
    cert=crisp-out/certify_verdicts/cert/certify.p_low
    [[ $("$vmc_check" cex "$cert/top.aag" "$cert/witness") == 'VERIFIED UNSAFE' ]]
    tampered "sed -i '4,\$s/1/0/g' witness" cex tampered/top.aag tampered/witness
    run 3 certify bounded
    has '  certificate  certify.p_low  none  a bounded result has no certificate'

    # The design of a proof is a binary file, and the same as the one that EBMC writes.
    CRISP_CHECK_TOP=1 run 0 certify-compose
    cert=crisp-out/certify-compose/cert/certify.p_sum
    has "  certificate  certify.p_sum  VERIFIED SAFE  $cert"
    [[ $(head -c 4 "$cert/top.aig") == 'aig ' && ! -e $cert/top.aag && ! -e $cert/formulas.json ]]
    [[ $(< "$cert/vmc-check.log") == 'VERIFIED SAFE' ]]
    grep -Fq '"top": "top.aig"' "$cert/manifest.json"
    [[ $("$vmc_check" compose "$cert/manifest.json") == 'VERIFIED SAFE' ]]
    [[ $("$vmc_check" kind "$cert/first/circuit.aig" "$cert/first") == 'VERIFIED SAFE' ]]
    [[ $(tr -d ' \n' < "$cert/assumptions.json") == '[]' ]]
    tampered "printf 'c\\na comment\\n' >> top.aig" compose tampered/manifest.json
    # The hashes only detect damage. The proofs decide without them, too.
    unhashed="sed -i '/sha256/,\$d; /lift/s/,\$/}/' manifest.json;"
    rm -rf unhashed
    cp -r "$cert" unhashed
    (cd unhashed && eval "$unhashed")
    [[ $("$vmc_check" compose unhashed/manifest.json) == 'VERIFIED SAFE' ]]
    # Another next state of a register in the cone is another design. In ASCII, the design itself is still accepted.
    latch=$(awk '$1 == "latches" { print $2 }' "$cert/coi.map")
    for change in 0 1; do
        rewrite="'$vmc_check' aag top.aig | awk 'NR == 1 { n = \$3 + 2 + $latch } NR == n && $change { \$2 += \$2 % 2 ? -1 : 1 } 1' > t; mv t top.aig"
        if ((change)); then tampered "$unhashed $rewrite" compose tampered/manifest.json
        else (cd unhashed && eval "$rewrite"); [[ $("$vmc_check" compose unhashed/manifest.json) == 'VERIFIED SAFE' ]]; fi
    done
    has 'cone of influence check failed'
    tampered "$unhashed : > first/kstep.lrat" compose tampered/manifest.json
    tampered "$unhashed truncate -s -4 first/sim.lrat" compose tampered/manifest.json
    # The obligations are about the cone of the proof. A wrong map of it is no proof about the design.
    grep -Fq '"coi": {"circuit": "red.aig", "map": "coi.map"}' "$cert/manifest.json"
    tampered "$unhashed sed -i 's/^\(inputs\) \([0-9]*\) \([0-9]*\)/\1 \3 \2/' coi.map" compose tampered/manifest.json
    has 'cone of influence check failed'
    tampered "$unhashed cp second/circuit.aig first/circuit.aig" compose tampered/manifest.json
    tampered "$unhashed sed -i 's/\"hop\": 2/\"hop\": 0/' manifest.json" compose tampered/manifest.json
    tampered "$unhashed sed -i '0,/\"inputs\": \[\([0-9]*\), \([0-9]*\),/s//\"inputs\": [\2, \1,/' manifest.json" compose tampered/manifest.json
    # The manifest covers the list of the design's assumptions.
    run 0 compose-assume certified
    cert=crisp-out/compose-assume_certified/cert/compose_assume.p_goal
    has "  certificate  compose_assume.p_goal  VERIFIED SAFE  $cert"
    has '"name": "compose_assume.u_cell.a_room"' "$cert/assumptions.json"
    tampered "echo '[]' > assumptions.json" compose tampered/manifest.json
    # A circular proof. It is wrong if the stages assume each other in the same cycle, or if neither range holds.
    CRISP_ABC=$work/none run 0 certify-circular ring
    cert=crisp-out/certify-circular_ring/cert/circular.p_sum
    has "  certificate  circular.p_sum  VERIFIED SAFE  $cert"
    [[ $(grep -o strict_past "$cert/manifest.json" | wc -l) == 2 ]]
    tampered "$unhashed sed -i 's/strict_past/same_cycle/' manifest.json" compose tampered/manifest.json
    has 'same-cycle use of right needs a larger hop'
    # The verified checker names the obligations whose traces break the proof. They do not refute the goal.
    lost='external:false {model} {certificate}' # a backend that never has an answer
    CRISP_IC3_BACKEND=$lost run 3 certify-circular broken
    cert=crisp-out/certify-circular_broken/cert/circular.p_sum
    has '  obligation left  refuted'
    has '  circular.p_sum  unknown'
    has "  certificate  circular.p_sum  VERIFIED BLAME left  $cert/left/witness"
    has "  certificate  circular.p_sum  VERIFIED BLAME right  $cert/right/witness"
    [[ $(grep -c '  certificate  ' out) == 2 ]]
    [[ $("$vmc_check" compose-cex "$cert/manifest.json" left "$cert/left/witness") == 'VERIFIED BLAME left' ]]
    blame="compose-cex tampered/manifest.json"
    unhashed="sed -i '/sha256/,\$d' manifest.json; sed -i '\$s/,\$/}/' manifest.json;"
    tampered "$unhashed" $blame sum tampered/left/witness
    has 'the witness has 5 latches, and the module 1'
    for change in "sed -i '4,\$s/1/0/g' left/witness" "sed -i 4d left/witness"; do
        tampered "$unhashed $change" $blame left tampered/left/witness
        has 'counterexample check failed'
    done
    # Both ranges broken, and a circuit of `sum' that no longer assumes them: the design decides, not the circuit.
    tampered "$unhashed '$vmc_check' aag sum/circuit.aig | sed '1s/ 4\$//; 14,17d' > c; mv c sum/circuit.aig
        sed -i 's/\"now\": \[0, 1, 2, 3\]/\"now\": []/' manifest.json; printf '1\\nb0\\n0\\n001100000000\\n001011111111\\n.\\n' > sum/witness" \
        $blame sum tampered/sum/witness
    has 'step 1 breaks the guarantee of left, which sum may assume'
    tampered "cp sum/circuit.aig left/circuit.aig" $blame left tampered/left/witness
    has "SHA-256 of 'left/circuit.aig' does not match"
    # A reduction that is good enough for a proof: it leaves out a constraint of the design.
    tampered "$unhashed '$vmc_check' aag red.aig | awk 'NR == 1 { k = \$3 + \$4 + \$5 + \$7 + 2; \$8-- } NR != k' > r; mv r red.aig" \
        $blame left tampered/left/witness
    has 'the reduction is not exact, so counterexamples do not carry over'
    # A run of the design that violates the goal does refute it.
    CRISP_ABC=$work/none run 1 certify-circular broken
    has '  circular.p_sum  refuted'
    has "  certificate  circular.p_sum  VERIFIED CEX  $cert"
    has "  certificate  circular.p_sum  VERIFIED BLAME left in the design  $cert"
    tampered "$unhashed sed -i '4,\$s/1/0/g' witness" $blame tampered/witness
    has 'REJECTED: not a counterexample'
    for task in pdr kind bdd bmc; do dead dead "certified_$task"; done
    dead dead-compose certified
    run 1 certify-model
    has '  certificate  output0  VERIFIED UNSAFE  crisp-out/certify-model/cert/output0'
    has '  certificate  output1  VERIFIED SAFE  crisp-out/certify-model/cert/output1'
    # Any IC3 backend may look for invariants and runs. None is trusted.
    for backend in quantum 'external:prover {model}'; do
        CRISP_IC3_BACKEND=$backend run 2 certify open
        has CRISP_IC3_BACKEND err
    done
    # This one claims that all states are an invariant.
    cat >liar <<'EOF'
#!/bin/sh
head -n 1 "$1" | { read -r _ _ _ latches _; awk -v "n=$latches" 'BEGIN { print "aag", n, n, 0, 1, 0; while (n > i) print 2 * ++i; print 1 }'; } >"$2"
EOF
    chmod +x liar
    backends=(builtin)
    command -v "${CRISP_ABC:-yosys-abc}" >/dev/null && backends+=(abc)
    [[ -x $root/build/tests/crisp-ic3 ]] && backends+=("external:$root/build/tests/crisp-ic3 {model} {certificate}")
    for backend in "${backends[@]}"; do
        CRISP_IC3_BACKEND=$backend run 1 certify open
        has '  certificate  certify.p_even  VERIFIED SAFE'
        has '  certificate  certify.p_twin  VERIFIED SAFE'
        has '  certificate  certify.p_low  VERIFIED UNSAFE'
    done
    cert=crisp-out/certify_open/cert/certify.p_even
    tampered "$unhashed '$work/liar' proof/circuit.aig proof/inv.aig" compose tampered/manifest.json
    CRISP_IC3_BACKEND="external:$work/liar {model} {certificate}" run 3 certify open
    [[ $(grep -c 'VERIFIED' out) == 0 ]]
    # The certified design has the reset that the sampled values of sample-reset.sv rely on.
    run 1 sample-reset certified
    has '  certificate  sample_reset.p_past  VERIFIED SAFE  '
    has '  certificate  sample_reset.p_bug  VERIFIED UNSAFE  '
    # Crisp reports the answer of vmc-check, here on empty proofs.
    printf '#!/bin/sh\n: > "$4"\nexit 20\n' > no-proof
    chmod +x no-proof
    CRISP_CADICAL=$work/no-proof run 2 certify-compose
    has '  certify.p_sum  proved (composed)  '
    has '  certificate  certify.p_sum  REJECTED  crisp-out/certify-compose/cert/certify.p_sum: '
    # Crisp itself proves that the modules are parts of the design.
    has '(cone: first/base0, cone: first/kstep, cone: second/base0, cone: second/kstep, cone: sum/base0, cone: sum/kstep)'
fi

# Spec 50: BTOR2 and AIGER models run directly, with EBMC's property names and
# verdicts (as ebmc FILE --k-induction --bound 5), and no vacuity check.
run 1 model btor
if grep -Fq ', frontend ' out; then exit 1; fi
has 'count_full  refuted'
has 'stuck_set  proved'
[[ -s crisp-out/model_btor/count_full.vcd ]]
grep -Fxq $'final\tstuck_set\t\tproved\t\tnot applicable' "$(progress_file)"
run 1 model aag
has 'output0  refuted'
has 'output1  proved'
has '1 task, 1 proved, 0 passed, 1 refuted, 0 unknown; vacuity: 0 triggered, 0 not triggered, 0 never triggered, 0 unchecked'
# A constraint that dead-ends after the bad frame does not hide the counterexample.
run 1 model dead
has 'reach_3  refuted'
[[ -s crisp-out/model_dead/reach_3.vcd ]]
# Schedule 2.23: a constant-array init runs on EBMC's SAT backend at level word, not Yices.
run 1 model array
has 'level word (MiniSAT: BTOR2 constant array)'
has 'read_5  refuted'
[[ $(grep '^#' crisp-out/model_array/read_5.vcd | tail -n 1) == '#1' ]]
# Spec 56: a refuted model property also gets its HWMCC witness next to the VCD,
# which replays on the unmodified file (when the simulator is on PATH).
[[ -s crisp-out/model_aag/output0.cex && -s crisp-out/model_dead/reach_3.cex ]]
if command -v aigsim >/dev/null; then aigsim -c -m "$root/tests/cases/model.aag" crisp-out/model_aag/output0.cex >/dev/null
else echo 'note: aigsim is not on PATH; output0.cex not replayed'; fi
if command -v btorsim >/dev/null; then btorsim -c "$root/tests/cases/model-dead.btor2" crisp-out/model_dead/reach_3.cex >/dev/null
else echo 'note: btorsim is not on PATH; reach_3.cex not replayed'; fi
# An unwritable optional witness destination cannot change a certified refutation.
blocked=crisp-out/model_dead/reach_3.cex
rm -- "$blocked"
mkdir -- "$blocked"
touch "$blocked/keep"
run 1 model dead
has 'reach_3  refuted'
has 'no HWMCC witness: write-failed'
[[ -s crisp-out/model_dead/reach_3.vcd && -f $blocked/keep ]]
rm -- "$blocked/keep"
rmdir -- "$blocked"
# A reason from the worker removes a stale regular witness without hiding the refutation.
mkdir -p crisp-out/model_unavailable
printf 'stale witness\n' > crisp-out/model_unavailable/nested_read.cex
run 1 model unavailable
has 'nested_read  refuted'
has 'no HWMCC witness: array-value-unsupported'
[[ -s crisp-out/model_unavailable/nested_read.vcd && ! -e crisp-out/model_unavailable/nested_read.cex ]]
# Only a justice property: EBMC's k-induction stops with its own message (exit 2).
run 2 model justice
has 'there is no property suitable for k-induction' err
# Without Spot on PATH the model tasks still run: Crisp never lowers anything through it for them.
no_spot_path=$(IFS=:; for dir in $PATH; do [[ -x $dir/ltl2tgba ]] || printf '%s:' "$dir"; done)
if PATH=$no_spot_path command -v ltl2tgba >/dev/null; then exit 1; fi
for case in 'btor count_full stuck_set' 'aag output0 output1'; do
    read -r task refuted proved <<< "$case"
    status=0
    timeout 11 env PATH="$no_spot_path" "$root/build/crisp" "$root/tests/cases/model.salt" "$task" >out 2>err || status=$?
    [[ $status == 1 ]]
    has "$refuted  refuted"
    has "$proved  proved"
done

# A name longer than a file name may be gives one file per name, which starts with the name and ends in its hash.
run 1 long-name whole
[[ $(grep -c ' refuted .* crisp-out/long-name_whole/long_top\.p_long_name_.*%~[0-9a-f]\{64\}\.vcd' out) == 2 ]]
for wave in crisp-out/long-name_whole/*.vcd; do valid_vcd "$wave"; done
[[ $(ls crisp-out/long-name_whole/*.vcd | wc -l) == 2 ]]
run 3 long-name local
valid_vcd crisp-out/long-name_local/veval/*/*.vcd

# The omitted frontend and both explicit selections check the same design.
for fe_task in default_fe native_fe slang_relaxed; do
    run 1 frontend-slang "$fe_task"
    has 'frontend_slang.p_bound  passed'
    has 'frontend_slang.p_never_two  refuted'
    [[ -s "crisp-out/frontend-slang_${fe_task}/frontend_slang.p_never_two.vcd" ]]
done
has 'frontend slang' out
run 2 frontend-slang slang_strict
has 'unconnected-input-port' err

# The same named capture in a whole-design proof, a cut and a local session.
run 0 named-pipe proof
has_vacuity main.a_pipe proved triggered
run 1 named-pipe bug
has_vacuity main.a_pipe refuted triggered
awk -v fixture=named-pipe -v require_certificate=1 -f "$root/tests/cases/check-witness.awk" \
    crisp-out/named-pipe_bug/main.a_pipe.vcd
run 0 named-low proof
has_vacuity low.a_pipe proved triggered
has_vacuity low.a_two proved triggered
run 1 named-low bug
has_vacuity low.a_pipe refuted triggered
has_vacuity low.a_two refuted triggered
awk -v fixture=named-pipe -v active_low=1 -v require_certificate=1 \
    -f "$root/tests/cases/check-witness.awk" crisp-out/named-low_bug/low.a_pipe.vcd
run 3 named-pipe cut
has 'obligation close  refuted'
has 'main.a_pipe  unknown'
valid_vcd crisp-out/named-pipe_cut/obligations/close.vcd
run 3 named-pipe resident
has_vacuity main.a_pipe passed triggered
has_vacuity main.same passed triggered
has 'local counterexample in main.u'
valid_vcd crisp-out/named-pipe_resident/veval/main.wrong/main.u.vcd

# Simultaneous A/B edges sample the old value. A later B sees the update.
run 1 slang-semantics cdc
has 'multi-clock auto'
has 'coincidence.inc  refuted'
has 'coincidence.strict  passed'
wave=crisp-out/slang-semantics_cdc/coincidence.inc.vcd
has 'posedge coincidence.A' "$wave"
has 'posedge coincidence.B' "$wave"
run 2 slang-semantics single
has 'multi-clock off'
has 'multiple clock domains' err

# Two cycles reach count 2. Two slots allow at most one rising edge.
run 1 slang-semantics cycle
has 'main.cycle_two  refuted'
has 'b10 main.count' crisp-out/slang-semantics_cycle/main.cycle_two.vcd
run 0 slang-semantics cycle --multi-clock
has 'multi-clock on'
has 'main.cycle_two  passed'

run 0 slang-semantics prove
has 'counter.p_range  proved'
run 0 slang-semantics induction
has 'pulse.equal_after_release  proved'
run 0 slang-semantics default_depth
has 'pulse.equal_after_release  passed'
# A cycle contains both levels of its clock, so no value of clk is sound there.
run 2 slang-semantics clock_data
has 'clock pulse.clk read as data' err

# Only explicit slots can separate the asynchronous and synchronous resets.
run 0 slang-semantics implicit
has 'pulse.equal_after_release  passed'
run 1 slang-semantics pulse
has 'multi-clock on'
has 'pulse.equal_after_release  refuted'
wave=crisp-out/slang-semantics_pulse/pulse.equal_after_release.vcd
valid_vcd "$wave"
has 'posedge pulse.rst' "$wave"
has '0pulse.async_q' "$wave"

# CLI switches enable both modes even on a task with an explicit off.
run 1 slang-semantics implicit --multi-clock --four-state
has 'multi-clock on, four-state on'
has 'pulse.equal_after_release  refuted'

run 1 slang-semantics xz
has 'four-state on'
has 'main.0.bad_x  refuted'
has 'main.1.2.bad_z  refuted'
wave=crisp-out/slang-semantics_xz/main.1.2.bad_z.vcd
valid_vcd "$wave"
has 'b01xz main.snapshot' "$wave"
has 'zmain.q' "$wave"

run 1 slang-semantics auto_xz
has 'multi-clock auto, four-state on'
has 'main.transfer  passed'
has 'main.mutant  refuted'
has 'xmain.q' crisp-out/slang-semantics_auto_xz/main.mutant.vcd

run 1 slang-semantics combined
has 'multi-clock on, four-state on'
has 'main.transfer  passed'
has 'main.history  passed'
has 'main.mutant  refuted'
wave=crisp-out/slang-semantics_combined/main.mutant.vcd
has $'final\tmain.mutant\t\trefuted\t'"$wave" "$(progress_file)"
valid_vcd "$wave"
# Bus conflict, capture, release, then asynchronous reset in settled slots.
awk '
    /^#/ {slot = $0}
    $1 == "xmain.bus" && slot == "#0" {conflict = 1}
    $1 == "xmain.q"   && slot == "#1" {capture = 1}
    $1 == "zmain.bus" && slot == "#2" {release = 1}
    $1 == "0main.q"   && slot == "#4" {reset = 1}
    END {exit !(conflict && capture && release && reset)}
' "$wave"

# The worker runs outside the SALT directory. Both the design and the
# contract must resolve there, and only start-reset forces initial reset.
for task in start strict; do
    run 0 clock-gate "$task"
    has 'gated.contract start-reset'
    grep -Eq '^  gated\.p_initial_two  passed .*bmc depth 8.*  triggered$' out
done
run 1 clock-gate free
has 'gated.contract, depth 8'
grep -Eq '^  gated\.p_initial_two  refuted .*  triggered$' out
[[ -s crisp-out/clock-gate_free/gated.p_initial_two.vcd ]]
run 2 clock-gate invalid
has 'ENV1/ENV2 port binding mismatch' err

# Verilog tasks write no HWMCC witness.
[[ -z $(find crisp-out -name '*.cex' ! -path 'crisp-out/model_*' ! -path 'crisp-out/certify-model/*') ]]

python3 "$root/tests/cases/progress.py" "$root"
echo 'EBMC cases passed (Specs 3, 8, 11, 18, 19, 20, 21, 23, 25, 29, 30, 47, 50, 55, and 56).'
