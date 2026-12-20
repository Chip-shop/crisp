#!/usr/bin/env bash
# Spec 49: the bundled GPL-3.0 solvers (BUNDLE_SOLVERS=on), as separate programs in build/solvers/bin.
# yices-smt2: the official static release binary. ltl2tgba: built statically from the Spot release tarball.
# The exact source tarballs stay in build/solvers/src for upload next to the archive (GMP's: release/cvc5.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
YICES=2.6.5 YICES_TAG=Yices-2.6.5 YICES_GMP=6.2.1 SPOT=2.15.1
YICES_BIN_SHA=d6c9465c261e4f4eabd240d0dd9dff5e740fca2beb0042de15f67954bbc70cce
YICES_SRC_SHA=46a93225c1e14ee105e573bb5aae69c8d75b5c65d71e4491fac98203cb0182f3
YICES_GMP_SRC_SHA=eae9326beb4158c386e39a356818031bd28f3124cf915f8c5b1dc4c7a36b4d7c
SPOT_SRC_SHA=65013a2edf3f314854d7619888145f52c8dd36bfd27894d9db9b272d9a16ce4b
out=$PWD/build/solvers
mkdir -p "$out/bin" "$out/src" "$out/work"

fetch() {  # url file sha256
    [ -f "$2" ] || curl -sS --fail --location --retry 3 --output "$2.part" "$1"
    [ -f "$2" ] || mv "$2.part" "$2"
    echo "$3  $2" | sha256sum --check --status || { echo "solvers.sh: sha256 mismatch for $2" >&2; exit 1; }
}

fetch "https://github.com/SRI-CSL/yices2/releases/download/$YICES_TAG/yices-$YICES-x86_64-pc-linux-gnu-static-gmp.tar.gz" \
    "$out/work/yices-$YICES-bin.tar.gz" $YICES_BIN_SHA
fetch "https://github.com/SRI-CSL/yices2/archive/refs/tags/$YICES_TAG.tar.gz" "$out/src/yices-$YICES-src.tar.gz" $YICES_SRC_SHA
fetch "https://ftp.gnu.org/gnu/gmp/gmp-$YICES_GMP.tar.bz2" "$out/src/gmp-$YICES_GMP.tar.bz2" $YICES_GMP_SRC_SHA
fetch "https://www.lrde.epita.fr/dload/spot/spot-$SPOT.tar.gz" "$out/src/spot-$SPOT.tar.gz" $SPOT_SRC_SHA

if [ ! -x "$out/bin/yices-smt2" ]; then
    tar -xzf "$out/work/yices-$YICES-bin.tar.gz" -C "$out/work"
    install -m755 "$out/work/yices-$YICES/bin/yices-smt2" "$out/bin/yices-smt2"
fi

if [ ! -x "$out/work/spot-$SPOT/bin/ltl2tgba" ]; then
    tar -xzf "$out/src/spot-$SPOT.tar.gz" -C "$out/work"
    (cd "$out/work/spot-$SPOT" &&
        ./configure --disable-shared --enable-static --disable-python --disable-devel \
            LDFLAGS='-static-libstdc++ -static-libgcc' > configure.log &&
        for d in picosat buddy lib ltdl spot; do make -j"${JOBS:-4}" -C $d >> build.log || exit 1; done &&
        make -j"${JOBS:-4}" -C bin ltl2tgba >> build.log)
fi
# Stripped: Spot's default -g build is 139 MB, stripped 6 MB.
install -s -m755 "$out/work/spot-$SPOT/bin/ltl2tgba" "$out/bin/ltl2tgba"
"$out/bin/yices-smt2" --version | head -1
"$out/bin/ltl2tgba" --version | head -1
