# Third-party notices

Crisp is under the BSD 3-Clause License (`LICENSE`). The release archive also contains the programs and
libraries below. Full license texts are in `licenses/`. Versions are those pinned by the Crisp commit the
archive was built from; `crisp --version` prints the EBMC, MALT and slang commits. Every copyleft component whose
license requires corresponding source has its exact source uploaded with the archive (listed below with its sha256);
components covered by a runtime or skeleton exception are acknowledged below without a source asset.

## `bin/crisp`

Crisp, linked with:
- **EBMC** (hw-cbmc fork, https://github.com/Chip-shop/ebmc) and **CBMC** (https://github.com/diffblue/cbmc):
  BSD-style licenses, `licenses/EBMC.txt` and `licenses/CBMC.txt`.
- **MiniSat 2.2.1** (http://minisat.se), as used by CBMC: MIT, `licenses/MiniSat.txt`.
- **veval** (`src/components/veval`): BSD-style, `licenses/veval.txt`.

## `bin/ebmc` and `bin/ebmc-slang`

EBMC with CBMC and MiniSat 2.2.1, as above, and the Slang front end of Crisp (`src/slang-to-ebmc`).

## `bin/slang`

- **slang** v11.0.0 (https://github.com/MikePopoloski/slang): MIT, `licenses/slang.txt`. It includes
  {fmt} 12.1.0 (MIT, `licenses/fmt.txt`), mimalloc 3.3.2 (MIT, `licenses/mimalloc.txt`), Boost.Unordered
  (BSL-1.0, `licenses/BSL-1.0.txt`) and BS::thread_pool (MIT, Barak Shoshany).
- `bin/crisp` and `bin/ebmc` embed slang with the PLENA compatibility patch
  (`src/slang-to-ebmc/slang-v11-plena.patch`).

## `bin/malt`

**MALT** (https://github.com/Chip-shop/malt), BSD-3-Clause, `licenses/MALT.txt`.
The Rust CLI links slang and {fmt} as above, plus CaDiCaL rel-2.1.3-elevate (MIT, `licenses/CaDiCaL.txt`).

## `bin/vmc-check`

**vmc-check** (https://github.com/Chip-shop/vmc-check), BSD-3-Clause, same copyright and text as `LICENSE`.
Built with the Lean 4 version pinned in the checker's `lean-toolchain`.

## `bin/smart` (optional legacy build)

- **MALT / SMART** (https://github.com/Chip-shop/malt): BSD-3-Clause, `licenses/MALT.txt`.
- Linked with EBMC and CBMC (as above) and nlohmann/json 3.11.3 (MIT, Niels Lohmann).
- Linked statically with **cvc5 1.4.2** (https://github.com/cvc5/cvc5): modified BSD, `licenses/cvc5.txt`,
  which also covers its bundled MiniSat code. Built, like cvc5's official static package, from a git
  checkout of the `cvc5-1.4.2` tag at commit `282d5e0c84baf49c780704c532f87ba66d8b513d`, with
  `configure.sh unrestricted --auto-download --static --no-static-binary` (`release/cvc5.sh`); cvc5 downloads and links:
  - **GMP 6.3.0**, **MPFR 4.2.2** and **LibPoly 0.2.1**: LGPL-3.0, `licenses/LGPL-3.0.txt`. Corresponding source,
    published next to this archive (the exact tarballs cvc5 1.4.2 pins):
    - `gmp-6.3.0.tar.bz2` (https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.bz2), sha256
      `ac28211a7cfb609bae2e2c8d6058d66c8fe96434f740cf6fe2e47b000d1c20cb`; built by cvc5 with
      `configure --disable-shared --enable-static --with-pic --enable-cxx`;
    - `mpfr-4.2.2.tar.xz` (https://ftp.gnu.org/gnu/mpfr/mpfr-4.2.2.tar.xz), sha256
      `b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01`; built with `configure --disable-shared
      --enable-static --with-pic --disable-maintainer-mode` and cvc5's GMP;
    - `libpoly-0.2.1.tar.gz` (https://github.com/SRI-CSL/libpoly/archive/refs/tags/v0.2.1.tar.gz), sha256
      `f9920afc876f998633348b9cbfcf180757ada48cc872040256c60ad0707b5a0f`; built with CMake
      `-DCMAKE_BUILD_TYPE=Release -DLIBPOLY_BUILD_STATIC=ON -DLIBPOLY_BUILD_STATIC_PIC=ON -DLIBPOLY_BUILD_PYTHON_API=OFF
      -DBUILD_TESTING=OFF` and cvc5's GMP.

    As the LGPL requires, you may relink `smart` against modified versions of these libraries: build Crisp from
    source with `release/cvc5.sh` using your library and `make smart CVC5_ROOT=build/cvc5` (see `README.md`); we also
    provide the object files of `smart` on request.
  - **CaDiCaL** rel-2.1.3-elevate (MIT, `licenses/CaDiCaL.txt`) and **SymFPU** 1.2.0 (used under its BSD-3-Clause
    option, `licenses/symfpu.txt`).

## `bin/yices-smt2`

**Yices 2.6.5** (https://github.com/SRI-CSL/yices2), GPL-3.0 (`licenses/GPL-3.0.txt`), statically linked with
**GMP 6.2.1** (LGPL-3.0, `licenses/LGPL-3.0.txt`). This is SRI's official release binary
`yices-2.6.5-x86_64-pc-linux-gnu-static-gmp.tar.gz` (sha256
`d6c9465c261e4f4eabd240d0dd9dff5e740fca2beb0042de15f67954bbc70cce`), unchanged; it is statically linked against
GMP 6.2.1. Corresponding source, published next to this archive:
- `yices-2.6.5-src.tar.gz`: the `Yices-2.6.5` tag archive
  (https://github.com/SRI-CSL/yices2/archive/refs/tags/Yices-2.6.5.tar.gz), sha256
  `46a93225c1e14ee105e573bb5aae69c8d75b5c65d71e4491fac98203cb0182f3`;
- `gmp-6.2.1.tar.bz2` (https://ftp.gnu.org/gnu/gmp/gmp-6.2.1.tar.bz2), sha256
  `eae9326beb4158c386e39a356818031bd28f3124cf915f8c5b1dc4c7a36b4d7c`.

Upstream's static build recipe (`doc/COMPILING` and `doc/GMP` in the Yices source): build GMP 6.2.1 as a static
library (`./configure --disable-shared --enable-static && make`), then in the Yices source run
`autoconf && ./configure --with-static-gmp=<gmp>/.libs/libgmp.a --with-static-gmp-include-dir=<gmp>` and
`make static-distribution` (default `MODE=release`); `yices-smt2` is in the resulting static distribution's `bin/`.

## `bin/ltl2tgba`

**Spot 2.15.1** (https://spot.lre.epita.fr), GPL-3.0 (`licenses/GPL-3.0.txt`), including BuDDy 2.3a
(`licenses/BuDDy.txt`), PicoSAT (MIT, `licenses/PicoSAT.txt`) and libltdl (LGPL-2.1, `licenses/LGPL-2.1.txt`). Built from `spot-2.15.1.tar.gz` (https://www.lrde.epita.fr/dload/spot/spot-2.15.1.tar.gz,
sha256 `65013a2edf3f314854d7619888145f52c8dd36bfd27894d9db9b272d9a16ce4b`), published next to this archive, with
`./configure --disable-shared --enable-static --disable-python --disable-devel
LDFLAGS='-static-libstdc++ -static-libgcc'`, then `make -C` each of `picosat buddy lib ltdl spot` and `make -C bin ltl2tgba`, then stripped
(`release/solvers.sh`).

## GCC runtime and Bison parsers

All programs built here link libstdc++ and libgcc statically from GCC 14.2.1 (`gcc-toolset-14-gcc-14.2.1-11.el8_10`),
GPL-3.0 with the GCC Runtime Library Exception (`licenses/GCC-exception-3.1.txt`, with `licenses/GPL-3.0.txt`).
Parsers generated by GNU Bison (in EBMC, CBMC and SMART) are covered by Bison's skeleton exception, so they carry the
license of the program they are part of.
