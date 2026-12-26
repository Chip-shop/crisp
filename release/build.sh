#!/usr/bin/env bash
# Spec 49: build the Linux x86_64 release archive inside release/Containerfile (AlmaLinux 8, glibc 2.28,
# GCC 14), with libstdc++ and libgcc linked statically. Check the result with release/check.sh.
# usage: release/build.sh VERSION      environment: BUNDLE_SOLVERS=on|off (default on), JOBS (default 4)
set -euo pipefail
cd "$(dirname "$0")/.."
version=$1 jobs=${JOBS:-4} bundle=${BUNDLE_SOLVERS:-on}
export LDFLAGS='-static-libstdc++ -static-libgcc'   # the CMake projects: slang and SMART
link='LINKFLAGS=-static-libstdc++ -static-libgcc'   # EBMC and Crisp, linked by CBMC's makefiles

if [ "$bundle" = on ]; then JOBS=$jobs release/solvers.sh; fi
if [ "${BUNDLE_SMART:-off}" = on ]; then
    JOBS=$jobs release/cvc5.sh
    export CVC5_ROOT=build/cvc5
fi

# Rust requests -lstdc++ and -lgcc_s explicitly. Resolve both to GCC's static
# archives in the release build so the resulting binary needs only glibc.
mkdir -p build/static
ln -sf "$(g++ -print-file-name=libstdc++.a)" build/static/libstdc++.a
ln -sf "$(gcc -print-file-name=libgcc_eh.a)" build/static/libgcc_s.a
export RUSTFLAGS="-L native=$PWD/build/static"
make JOBS="$jobs" "$link" VERSION="$version" BUNDLE_SOLVERS="$bundle" dist
