#!/usr/bin/env bash
# Spec 49 smoke test of a release archive with no source tree: only the archive's bin/ and the system on PATH.
# usage: release/smoke.sh ARCHIVE.tar.gz WORKDIR
set -euo pipefail
archive=$(readlink -f "$1") work=$2
mkdir -p "$work" && cd "$work"
tar -xzf "$archive"
root=$(readlink -f crisp-*-linux-x86_64)
ex=$root/share/crisp/examples
export PATH="$root/bin:/usr/bin:/bin"

# expect EXIT 'line'... -- ARGS: run crisp, check the exit status and that each line is in the output.
expect() {
    local want=$1 lines=() status=0; shift
    while [ "$1" != -- ]; do lines+=("$1"); shift; done; shift
    crisp "$@" > out 2>&1 || status=$?
    cat out
    [ "$status" = "$want" ] || { echo "smoke: crisp $* exited $status, expected $want"; exit 1; }
    for l in "${lines[@]}"; do grep -Fq "$l" out || { echo "smoke: missing '$l'"; exit 1; }; done
}

crisp --version
expect 0 'token_formal.p_no_conflict  proved' -- "$ex/token/token.salt" prove
expect 1 'counter.p_range  refuted' 'counter.p_stop  passed' -- "$ex/level-word.salt" counter_bmc   # level word: Yices
expect 1 'counter.p_range  refuted' 'counter.p_stop  proved' -- "$ex/level-word.salt" counter_kind  # mode kind
expect 0 'buechi.p_quiet  proved' -- "$ex/buechi.salt" kind                                         # Spot
expect 0 'legal.p_follows  passed' -- "$ex/rtl-mode.salt" legal                                     # rtl-mode strict: slang
malt inspect --top counter -DSTOP=10 "$ex/counter.sv" > /dev/null
printf 'aag 0 0 0 1 0\n0\n' > trivial.aag
vmc-check info trivial.aag | grep -F 'well-formed true'
if [ -x "$root/bin/smart" ]; then
    smart --check-env || echo "smoke: smart --check-env exited $? (missing simulator tools are reported above)"
fi
echo "smoke: all checks passed"
