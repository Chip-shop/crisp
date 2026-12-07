#!/usr/bin/env bash
# Spec 49: cvc5 1.4.2 static, built from upstream source in the release container (glibc 2.28; cvc5's prebuilt
# static package needs glibc >= 2.32). Like that package, it is built from a git checkout of the cvc5-1.4.2 tag,
# so it reports the same version line ("cvc5 1.4.2 [git 282d5e0 on branch HEAD]"). Installed into build/cvc5
# with the package's layout, so SMART links it unchanged with CVC5_ROOT=build/cvc5. cvc5 fetches its own pinned
# dependencies: GMP 6.3.0, MPFR 4.2.2, CaDiCaL rel-2.1.3-elevate, LibPoly 0.2.1, SymFPU 1.2.0.
set -euo pipefail
cd "$(dirname "$0")/.."
COMMIT=282d5e0c84baf49c780704c532f87ba66d8b513d   # tag cvc5-1.4.2
prefix=$PWD/build/cvc5 src=$PWD/build/cvc5-src/cvc5
# Corresponding source of the LGPL libraries cvc5 links statically into smart (and GMP, also in yices-smt2): the
# exact tarballs cvc5 pins, from upstream, uploaded next to the archive from build/solvers/src.
sources=$PWD/build/solvers/src
mkdir -p "$sources"
fetch() {  # url file sha256
    [ -f "$2" ] || curl -sS --fail --location --retry 3 --output "$2.part" "$1"
    [ -f "$2" ] || mv "$2.part" "$2"
    echo "$3  $2" | sha256sum --check --status || { echo "cvc5.sh: sha256 mismatch for $2" >&2; exit 1; }
}
fetch https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.bz2 "$sources/gmp-6.3.0.tar.bz2" \
    ac28211a7cfb609bae2e2c8d6058d66c8fe96434f740cf6fe2e47b000d1c20cb
fetch https://ftp.gnu.org/gnu/mpfr/mpfr-4.2.2.tar.xz "$sources/mpfr-4.2.2.tar.xz" \
    b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01
fetch https://github.com/SRI-CSL/libpoly/archive/refs/tags/v0.2.1.tar.gz "$sources/libpoly-0.2.1.tar.gz" \
    f9920afc876f998633348b9cbfcf180757ada48cc872040256c60ad0707b5a0f
if "$prefix/bin/cvc5" --version 2>/dev/null | grep -Eq '^cvc5 1[.]4[.]2 ' && ls "$prefix"/lib*/libmpfr.a >/dev/null 2>&1; then exit 0; fi
[ -d "$src/.git" ] || git clone --quiet --depth 1 --branch cvc5-1.4.2 https://github.com/cvc5/cvc5.git "$src"
[ "$(git -C "$src" rev-parse HEAD)" = $COMMIT ] || { echo "cvc5.sh: cvc5-1.4.2 is not $COMMIT" >&2; exit 1; }
cd "$src"
python3 -m pip install --user --quiet pyparsing tomli   # cvc5's code generators
[ -d build ] || ./configure.sh unrestricted --auto-download --static --no-static-binary --no-pyvenv --prefix="$prefix"
make -C build -j"${JOBS:-4}" install
# The static install does not copy the dependency archives; SMART links them from the same directory.
libdir=$(dirname "$(ls "$prefix"/lib*/libcvc5.a)")
for lib in libgmp.a libgmpxx.a libmpfr.a libcadical.a libpicpoly.a libpicpolyxx.a; do
    [ -f "$libdir/$lib" ] || cp "$(ls build/deps/lib*/$lib | head -1)" "$libdir/"
done
"$prefix/bin/cvc5" --version | head -1
