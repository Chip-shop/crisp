# crisp

Crisp is formal verification for the LLM era. It aims to be:

- **Cheap.** Low cost in CPU, memory and setup.
- **Real proofs.** Sound, unbounded proofs. A bounded check is never passed off as a proof.
- **Fast failure feedback.** When a design, property or lemma is wrong, Crisp fails quickly with a
  counterexample or a clear diagnostic.

## Quick start

From a release: download the archive for your version (for example `crisp-26.12.6-linux-x86_64.tar.gz`) from the [Releases page](https://github.com/Chip-shop/crisp/releases):

```sh
tar -xzf crisp-26.12.6-linux-x86_64.tar.gz
cd crisp-26.12.6-linux-x86_64
export PATH="$PWD/bin:$PATH"
crisp share/crisp/examples/token/token.salt prove
```

Standard releases bundle Yices and Spot in `bin/`. For certified proofs, also put an
LRAT-capable `cadical` on `PATH`. MALT uses Verilator for RTL simulation.

From source (a C++20 toolchain, Flex, Bison, CMake and Python 3; the build fetches the rest):

```sh
git clone --recursive https://github.com/Chip-shop/crisp.git
cd crisp
make
./build/crisp examples/token/token.salt prove
```

## Distribution builds

`make crisp` remains a C++ build. For the additional distribution tools, use Rust 2024,
a C++20 compiler (`CXX`, defaulting to `c++`), and Elan for the Lean version pinned by
vmc-check.

```sh
make malt vmc-check
dist/bin/malt mine --help
make dist VERSION=26.12.25 BUNDLE_SOLVERS=off
```

The archive is under `build/dist/`. For the release container, build `release/Containerfile`
with `--build-arg DIST_TOOLS=on` and run `release/build.sh VERSION` to include Yices and Spot.

- `make malt` builds `src/components/smartVerilog/rust` with its lockfile, Slang's static
  libraries and CaDiCaL rel-2.1.3-elevate. Override `MALT_RUST_DIR`
  for a separate workspace. To reuse existing libraries, set `SLANG_ROOT`, `SLANG_BUILD_DIR`
  (including `lib/{libsvlang,libfmt}.a` or `lib64/{libsvlang,libfmt}.a` and generated
  headers) and `CADICAL_LIB_DIR` (CaDiCaL `rel-2.1.3-elevate` or compatible).
- `make vmc-check` builds the standalone checker in `src/components/vmc-check` or
  `VMC_CHECK_DIR`. Set `VMC_CHECK_BIN` to an existing executable to skip Lake entirely.
- `smart on` and `malt on` run `malt mine`. Build it with `make malt` and put Verilator
  on `PATH`. Set `CRISP_MALT` to override the executable.

## How it works

Crisp uses `frontend slang` by default for Verilog and SystemVerilog tasks.
Set `frontend native` in `[options]` to use EBMC's legacy Verilog frontend.
BTOR2 and AIGER models go directly to EBMC.

You describe a check in a `.salt` task file: the design files, the top module, the clock and reset, and
one or more tasks, each with a mode such as `bmc`, `kind`, `pdr` or `compose`. Crisp runs the tasks and exits with:

- **0** when every property holds. A `mode bmc` task also exits 0 when every property passed up to its
  bound; Crisp reports that as `passed`, never as `proved`.
- **1** when a property is refuted, with a counterexample.
- **2** on an input or engine error.
- **3** when the result is incomplete or unknown, for example a timeout or a task with no assertions.

Beyond the basic engines:

- `mode compose` builds a proof from cut obligations, each proved on its own.
- `smart on` mines extra assertions with Rust MALT ([Chip-shop/malt](https://github.com/Chip-shop/malt)).
- [`haggis on`](docs/usage.md#haggis) asks Haggis v3 for proof plans for undecided
  assertions. Crisp checks plans in-process, verifies certificates with Lean's
  `vmc-check` when `certify on`, and runs whole-design checks on unresolved
  assertions. Only Crisp decides verdicts. Set `CRISP_HAGGIS` to override the executable.
- `veval on` splits the check hierarchically with veval ([Chip-shop/slice](https://github.com/Chip-shop/slice)).

Everything else (task-file details, `rtl-mode`, the slang frontend, optional components and their tests,
lasso certificates, environment variables) is in [docs/usage.md](docs/usage.md).
