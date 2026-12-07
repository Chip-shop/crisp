#!/usr/bin/env bash
# Spec 49: build the Linux x86_64 release archive inside release/Containerfile (AlmaLinux 8, glibc 2.28,
# GCC 14), with libstdc++ and libgcc linked statically. Check the result with release/check.sh.
# usage: release/build.sh VERSION      environment: BUNDLE_SOLVERS=on|off (default on), JOBS (default 4)
set -euo pipefail
cd "$(dirname "$0")/.."
version=$1 jobs=${JOBS:-4} bundle=${BUNDLE_SOLVERS:-on}
export LDFLAGS='-static-libstdc++ -static-libgcc'   # the CMake projects: slang, SMART, goto-vv
link='LINKFLAGS=-static-libstdc++ -static-libgcc'   # EBMC and Crisp, linked by CBMC's makefiles

if [ "$bundle" = on ]; then JOBS=$jobs release/solvers.sh; fi
JOBS=$jobs release/cvc5.sh   # cvc5's prebuilt static package needs glibc >= 2.32
make JOBS="$jobs" "$link" VERSION="$version" crisp
make JOBS="$jobs" "$link" CVC5_ROOT=build/cvc5 smart
# goto-vv with its patched slang checkout (README, "goto-vv frontend").
if [ ! -d build/goto-vv-slang ]; then
    git clone --shared src/components/slang build/goto-vv-slang
    git -C build/goto-vv-slang checkout --detach "$(git rev-parse HEAD:src/components/slang)"
    git -C build/goto-vv-slang apply "$PWD/src/components/hw-cbmc/src/goto-vv/slang-v11-plena.patch"
fi
make -C src/components/hw-cbmc/src goto-vv SLANG_SOURCE="$PWD/build/goto-vv-slang" \
    CMAKE_ARGS=-DCMAKE_BUILD_TYPE=Release "$link"
make JOBS="$jobs" "$link" VERSION="$version" BUNDLE_SOLVERS="$bundle" CVC5_ROOT=build/cvc5 dist
