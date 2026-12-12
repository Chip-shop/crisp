# Using Crisp

This page covers what the [README](../README.md) leaves out: building from source, the task file, RTL
checks, the optional components and their tests, and lasso certificates.

## Building from source

Install GNU Make, a C and C++ toolchain with C++20 support, Flex, Bison, CMake 3.20
or later, Python 3, Git, curl, tar, unzip, and patch. The build fetches pinned sources
and dependencies.

`make` builds Crisp and slang, which `rtl-mode strict` uses. Set `JOBS` to change the
number of parallel build jobs (default 4), for example `make JOBS=2`.

## Running a task file

```sh
./build/crisp examples/token/token.salt prove
```

The token proof exits with status 0 and reports `token_formal.p_no_conflict` as
`proved`. Crisp prints the path of the per-run TSV under
`crisp-out/token_prove/`. Counterexample waveforms, when available, are VCDs
in the corresponding task output directory.

Crisp takes a `.salt` file and optional task names. Use the `[files]` section
for sources, `[design]` for the top module, `[options]` for the verification
mode, and `[resource]` for the timeout. The default timeout is 60 seconds.
Run `./build/crisp --help` for the command syntax.
A task may instead list a single BTOR2 or AIGER model (`.btor`, `.btor2`, `.aig`, `.aag`), which EBMC checks as `ebmc FILE` would, with only `mode`, `depth`, `level`, `properties` and `[resource]` applying.

Exit status 1 means an assertion was refuted, 2 indicates an input or engine
error, and 3 indicates an incomplete or unknown result, including a timeout or a
task with no assertions. Vacuity (whether an assertion's antecedent was
triggered) is reported separately in the output and does not change the exit status.

### Floating Verilog nets

In `[options]`, `undriven seq` (the default) lets floating bits vary each step.
`undriven const` holds an arbitrary initial value, and `undriven error` rejects
read-but-undriven bits. To mix the policies in one task, add exact, elaborated
net names, including the top instance:

```text
[options]
undriven error
undriven const top.selected_index
undriven seq top.bus_response
```

Explicitly listed nets are exempt from the task default. Each must be wholly
undriven and may appear only once per task. Nets connected through an `inout`
port cannot be listed. Per-signal policies apply to native Verilog checks
with SMART and veval off, outside `mode compose`.

### Composed proofs (`mode compose`)

`mode compose` proves the property named by `goal` from obligations, each a
separate check on the task's design, clock and reset. Write each obligation as
an `[obligation NAME]` section after `[options]`:

```text
[options]
mode compose
goal top.p_goal

[obligation inv]
mode kind
depth 4
property top.p_inv

[obligation close]
mode kind
depth 1
use inv
cut u_core.state
property top.p_goal
```

Each obligation takes `mode bmc`, `kind` or `pdr`, and exactly one `property`
by its full name (no wildcards). `depth` defaults to 20 for `bmc` and `kind`.
`cut NET...` frees the named nets as inputs in every cycle; the clock and
reset cannot be cut. `use NAME...` assumes the properties of earlier
obligations. `for PATTERN` repeats the obligation for each matching instance,
with the property and cuts relative to that instance. The task is `proved`
only when an obligation proves the goal with `kind` or `pdr` and every
obligation it depends on through `use` is proved. Otherwise it is `unknown`
and names the first failing obligation; a refuted obligation never refutes
the goal. `mode compose` needs `frontend native`, `smart off` and `veval off`.

## RTL checks (`rtl-mode`)

`rtl-mode relaxed` is the default. With `frontend native`, Crisp proceeds directly
to verification. Add `rtl-mode strict` to `[options]` to check the design with
slang first. `make` (or `make slang` alone) builds slang at
`src/components/slang/build/bin/slang`. Set `CRISP_SLANG` to use a different executable.

## Optional components and tests

Run `make test` with Spot's `ltl2tgba` and Yices's `yices-smt2` on `PATH`.
Word-level SMT tasks (`level word`) use Yices.

### goto-vv frontend

Set `frontend goto-vv` in `[options]` to compile `[files]` in file order as
one SystemVerilog compilation unit. Crisp passes `[design] include` and
`define` to goto-vv and reads the result with EBMC. The `[design] reset`
setting uses the same single-cycle reset path as `frontend native`.
Use `smart off` and `veval off` with this frontend.

Use `clock-gate-contract FILE [start-reset]` in `[options]` with
`frontend goto-vv`. Resolve `FILE` relative to the `.salt` file and omit
`[design] reset` when using a contract. Add `start-reset` to require reset
in the initial state.

Build goto-vv with a separate Slang v11.0.0 checkout and the PLENA
compatibility patch, following `src/components/hw-cbmc/COMPILING.md`:

```sh
make ebmc
git submodule update --init -- src/components/slang
git clone --shared src/components/slang build/goto-vv-slang
git -C build/goto-vv-slang checkout --detach 7ddf4059f79eff508dd486eb42fd650cdf320d52
git -C build/goto-vv-slang apply "$PWD/src/components/hw-cbmc/src/goto-vv/slang-v11-plena.patch"
make -C src/components/hw-cbmc/src goto-vv SLANG_SOURCE="$PWD/build/goto-vv-slang" CMAKE_ARGS=-DCMAKE_BUILD_TYPE=Release
make test-goto-vv
```

`rtl-mode strict` uses goto-vv's strict checks. `rtl-mode relaxed` permits
sized enum literal width mismatches, use before declaration and mixed
`initial`/`always_ff` drivers. Set `CRISP_GOTO_VV` to use a different
goto-vv executable.

### SMART

Run `make smart` to build SMART from the pinned MALT submodule against
Crisp's hw-cbmc submodule and install the pinned cvc5 package. Put Verilator on
`PATH` or run `make deps` to install the external simulator suite. Run
`src/components/smartVerilog/build/smart --check-env` to see which tools it uses.

Set `smart on` under `[options]` to mine assertions before verifying the original
design. SMART writes its checked assertions to
`crisp-out/<salt-name>[_<task>]/smart_assertion.sv`. Set `top` explicitly if
several modules are uninstantiated. SMART reads the design with the task's
`[design] include` and `define`, as the proof does. Run `make test-smart` with Verilator, Icarus,
and Python 3 to check the SMART integration. Set `CRISP_SMART` to use a different
SMART executable.

### veval

veval, `mode kind` and `mode pdr` require Spot's `ltl2tgba` on `PATH`. Set
`veval only` under `[options]` to lower
assertions and check their landing instances. `veval on` also checks remaining
assertions on the whole design. Crisp links its veval support into the checker.
Run `make veval` to build the standalone veval program.

## Lasso certificates

Set `CRISP_LASSO_JSON=1` to request an independently replayable JSON sidecar
for an explicit lasso found by EBMC on a whole-design safety check.

```sh
CRISP_LASSO_JSON=1 ./build/crisp tests/cases/lean-lasso.salt
```

Crisp prints a separate `witness` path under the task output directory. The name
identifies the progress file for that run. The sidecar contains the compiled
initial predicate, invariants, transitions, active assumptions and assertion,
plus the sampled scalar values, including RTL and monitor state. Its final
frame repeats the indexed loop entry. The verifier evaluates the back edge
against the transition expression and confirms the assertion fails at the
stated tick.

Version `crisp-safety-lasso-v1` supports Boolean and finite integer scalar
values and a restricted set of expressions. Unsupported expressions or absent
sample values produce a warning. VCD and verdict reporting continue normally.
Total-prefix and exact BDD verdicts have no lasso sidecar. Check that the
sidecar came from the desired Crisp run. Replay establishes correctness
relative to the exported compiled model.
