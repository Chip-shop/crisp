#!/usr/bin/env bash
# Spec 49 release checks on an unpacked archive directory:
# - no program needs a GLIBC_ symbol version newer than 2.28 (objdump -T);
# - ldd lists only glibc libraries (fully static programs list none);
# - THIRD_PARTY_NOTICES.md names every file in bin/ as `bin/<name>` and has no 'pending' license.
# usage: release/check.sh DIR
set -euo pipefail
dir=$1 fail=0
glibc='linux-vdso\.so\.1|libc\.so\.6|libmvec\.so\.1|libm\.so\.6|libpthread\.so\.0|libdl\.so\.2|librt\.so\.1|libutil\.so\.1|libresolv\.so\.2|ld-linux-x86-64\.so\.2'
for f in "$dir"/bin/*; do
    name=$(basename "$f")
    newest=$(objdump -T "$f" 2>/dev/null | grep -o 'GLIBC_[0-9.]*' | sed 's/GLIBC_//' | sort -V | tail -1 || true)
    if [ -n "$newest" ] && [ "$(printf '%s\n2.28\n' "$newest" | sort -V | tail -1)" != 2.28 ]; then
        echo "check: $name needs GLIBC_$newest (> 2.28)"; fail=1
    fi
    other=$(ldd "$f" 2>/dev/null | grep -Ev "^\s*(/[^ ]*/)?($glibc)( |$)|statically linked|not a dynamic executable" || true)
    if [ -n "$other" ]; then echo "check: $name links non-glibc libraries:"; echo "$other"; fail=1; fi
    grep -q "\`bin/$name\`" "$dir/THIRD_PARTY_NOTICES.md" || { echo "check: THIRD_PARTY_NOTICES.md does not cover bin/$name"; fail=1; }
    echo "check: bin/$name: newest GLIBC ${newest:-none (static)}"
done
if grep -qi pending "$dir/THIRD_PARTY_NOTICES.md"; then echo "check: THIRD_PARTY_NOTICES.md still has a pending license"; fail=1; fi
exit $fail
