# Using Crisp

This page covers what the [README](../README.md) leaves out: building from source, the task file, RTL
checks, the optional components and their tests, and lasso certificates.

## Building from source

Install GNU Make, a C and C++ toolchain with C++20 support, Flex, Bison, CMake 3.20
or later, Python 3, Git, curl, tar, unzip, and patch. The build fetches pinned sources
and dependencies.

`make` builds Crisp, the standalone slang executable and `build/ebmc-slang`, the EBMC
command line with the [Slang frontend](../src/slang-to-ebmc/README.md). Set `JOBS` to change the
number of parallel build jobs (default 4), for example `make JOBS=2`.

## Running a task file

```sh
./build/crisp examples/token/token.salt prove
```

The token proof exits with status 0 and reports `token_formal.p_no_conflict` as
`proved`. Crisp prints the path of the per-run TSV under
`crisp-out/token_prove/`. Counterexample waveforms, when available, are VCDs
in the corresponding task output directory. The file name is the property name;
one that is too long is cut, and ends in `%~` and a hash of the whole name.

Crisp takes a `.salt` file and optional task names. Use the `[files]` section
for sources, `[design]` for the top module, `[options]` for the verification
mode, and `[resource]` for the timeout. The default timeout is 60 seconds.
Run `./build/crisp --help` for the command syntax.
A task may instead list a single BTOR2 or AIGER model (`.btor`, `.btor2`, `.aig`, `.aag`), which EBMC checks as `ebmc FILE` would, with only `mode`, `depth`, `level`, `properties` and `[resource]` applying.

Exit status 1 means an assertion was refuted, 2 indicates an input or engine
error, and 3 indicates an incomplete or unknown result, including a timeout or a
task with no assertions. Vacuity (whether an assertion's antecedent was
triggered) is reported separately in the output and does not change the exit status.

### Constrained simulation (`mode simulate`)

With Verilator on `PATH`, use the following options for eight seeded runs of
256 rising edges each. Change `depth` to set the number of cycles per run.

```ini
[options]
mode simulate
depth 256
seed 1
```

Set `seed N` to run with consecutive Verilator seeds from `N` through `N+7`.
The first seed defaults to 1 and must be between 1 and 2147483640 inclusive.
This setting also controls simulation traces for `haggis on` and `haggis only`.

Slang elaborates the RTL and bound monitors. Set `clock` and `reset` in
`[design]` to override clock detection and conventional reset names such as
`rst_n`. Each run starts with one to four reset cycles, excluded from the
reported count. The simulator checks Boolean properties, `disable iff`,
`|->`, `|=>` and one-step sampled functions on a single positive edge.
An implication can delay its consequent by a fixed `##N` (up to 256 cycles).
It tries up to 256 input assignments per cycle. If none satisfy the supported
assumptions, the run ends before that edge.

A `passed` result covers only the reported samples. A `refuted` result
includes a VCD in the task output directory. Review diagnostics for skipped
assumptions before interpreting a failure. Unsupported assertions and checks
with no legal samples report `unknown`. Use `properties` to select assertions.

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
port cannot be listed. Both frontends support per-signal policies for cycle-based,
two-state checks with SMART, veval and Haggis off, outside `mode compose`.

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
obligations. `past NAME...` assumes the properties of any obligations, but
only in the cycles before the current one, so obligations can assume each
other in a circle. It needs safety properties. `for PATTERN` repeats the obligation for each matching instance,
with the property and cuts relative to that instance. The task is `proved`
only when an obligation proves the goal with `kind` or `pdr` and every
obligation it depends on through `use` or `past` is proved. Otherwise it is `unknown`
and names the first failing obligation; a refuted obligation never refutes
the goal. `mode compose` requires `smart off`, `veval off` and `haggis off`.

Obligations that do not depend on each other run at the same time, as many as
`[resource] thread` allows; each may use the memory that `ram` gives. `timeout`
covers the whole composition.

Every obligation also relies on the `assume property` statements in the design
files. Crisp does not prove them, so it names them below a proved goal, and in
`compose-report.md` with their locations:

```text
  NOTE: relies on 1 design-internal assumption(s): top.u_core.a_no_retry
```

### Certificates (`certify on`)

With `certify on` in `[options]` (default `off`), Crisp writes a certificate of each `proved` or `refuted`
property to `crisp-out/<task>/cert/<property>/` and runs `vmc-check` on it, a checker verified in Lean 4:

```text
  certificate  top.p_goal  VERIFIED SAFE  crisp-out/proof/cert/top.p_goal
```

| Result | Meaning |
|---|---|
| `VERIFIED SAFE`, `VERIFIED UNSAFE` | `vmc-check` accepted the proof or the counterexample |
| `VERIFIED CEX` | a composed proof fails, and `vmc-check` accepted a counterexample of the design; the goal is `refuted` |
| `VERIFIED BLAME ID` | a composed proof fails: obligation `ID` violates its contract, see below |
| `REJECTED` | `vmc-check` refused the certificate; exit status 2 |
| `none` | no certificate, with the reason; exit status 3 unless a property is refuted |

The design is an AIGER file whose bad state is the violated property: `top.aig`, in binary, for a proof, and `top.aag`
otherwise. Check a proof again with `vmc-check compose manifest.json` and a counterexample with
`vmc-check cex top.aag witness`; `vmc-check.log` has the output of the check that Crisp ran. A composed proof
gets one certificate for the goal, with one circuit per obligation; `use` is a `same_cycle` dependency there and
`past` a `strict_past` one.

The obligations are about the part of the design that the proof needs: the field `coi` of the manifest names this
circuit, `red.aig`, and `coi.map` says where its latches, inputs and gates come from. `vmc-check` verifies the
reduction, and its verdict is about the whole design. The proofs are binary LRAT, without the clauses that the refutation
does not need. CaDiCaL proves the properties; that each module is a part of the design, Crisp proves itself, since
copies of a gate with equal inputs are equal.

If a composed proof fails, because an obligation is refuted or open, the certificate says why. It has no proofs; each
refuted obligation has its trace in `ID/witness`, a run of `red.aig` in which only the module of `ID` has to follow the
design: every latch of the other modules is an input. ABC, or else the IC3 backend, searches for a counterexample of the
whole design for at most 30 s and a quarter of the time left; it is `witness`, a run of `red.aig`.

```text
  certificate  top.p_goal  VERIFIED CEX  crisp-out/proof/cert/top.p_goal
  certificate  top.p_goal  VERIFIED BLAME sender in the design  crisp-out/proof/cert/top.p_goal
  certificate  top.p_goal  VERIFIED BLAME sender  crisp-out/proof/cert/top.p_goal/sender/witness
```

`VERIFIED BLAME ID in the design`: in this run of the design, the contract of `ID` is the first one that fails.
`VERIFIED BLAME ID`: the module of `ID`, as it is in the design, violates its contract. In this run, the guarantees that
`ID` uses hold as long as it may assume them, and its own guarantee fails. `vmc-check` reads the guarantees from the
manifest (`guarantee`, nets of the design) and judges the run on the design, so a wrong `ID/circuit.aig` cannot blame a
module. This does not refute the goal. If no such run is found, the result is `none`: the cut nets may take values that
the design does not allow, because the contract is too weak. Check them again with `vmc-check compose-cex manifest.json witness` and
`vmc-check compose-cex manifest.json ID ID/witness`. Here `red.aig` keeps all constraints of the design: a
counterexample that breaks one is none, and `vmc-check` rejects a reduction without it.

The certificate covers this file, not the translation from Verilog to it. Assumptions are constraints of
that file, and so are the drivers of cut nets; `vmc-check` does not test whether they contradict each other.
`assumptions.json` lists the assumptions in the design: the name, the location, and the name of the constraint
in the design. For a proof, the manifest has its SHA-256, so `vmc-check` rejects a changed list.

A counterexample in AIGER ends at the bad state. In Verilog it has to go on forever, and the assumptions may allow no next
cycle: such a dead end violates nothing. So if a search finds a counterexample of a Verilog design, EBMC then has to find
an infinite run that violates the property, which becomes the witness; otherwise the property stays `unknown`. A run in
`ID/witness` is not checked for this, as it says nothing about the goal. In a model file, the bad state is enough.

Crisp needs these programs, from `PATH` or from the file that the variable names:

| Program | Variable | Use |
|---|---|---|
| `vmc-check` | `CRISP_VMC_CHECK` | the checker; it must know the fields `coi` and `guarantee` of a manifest and `compose-cex` |
| `cadical` | `CRISP_CADICAL` | CaDiCaL, for the LRAT proofs; Lean 4 includes it |
| `yosys-abc` | `CRISP_ABC` | optional: ABC, for more searches, see below |

In `mode pdr`, also of an obligation, Crisp's own IC3 tries first, for a quarter of the time left, and then EBMC decides.
The certificate contains the invariant that one of them found, which makes the property 1-inductive. Without one, or if
it has more than 5000 clauses, Crisp searches for a proof itself: with k-induction up to `depth` (without one, 1), first
without the constraints of the design and then with more and more of those around the property, then with the large
invariant, then with the IC3 backend and with PDR and BMC in ABC, also on the circuit without its equal nets, whose
equality is then an obligation of its own. In the unbounded modes, a tenth into the `timeout`, this search also starts for properties that
the engine has not decided. A certificate that `vmc-check` accepts decides them (`decided by its certificate`). With
`thread 1` the search replaces the engine at that point, otherwise both run.

If the engine and a certificate contradict each other, neither counts: the property is `unknown`, the certificate
`REJECTED`, and the exit status 2.

`CRISP_IC3_BACKEND` selects the engine of these searches. No backend is trusted: a proof in `mode pdr` counts only once
CaDiCaL confirms its invariant, and every certificate still has to pass `vmc-check`.

| `CRISP_IC3_BACKEND` | Engine |
|---|---|
| not set | Crisp's own IC3 (`src/ic3`), and ABC if it is installed |
| `builtin` | Crisp's own IC3 only |
| `abc` | ABC only |
| `ric3` | rIC3, from `PATH` or `CRISP_RIC3` |
| `external:COMMAND` | any program, e.g. `external:build/tests/crisp-ic3 {model} {certificate}` |

COMMAND is split at spaces and runs without a shell. `{model}` is a binary AIGER file with one property. The program
writes to `{certificate}` an AIGER witness, or a circuit in AIGER that proves the property: either an invariant, whose
input `k` is latch `k` of the model and whose outputs all hold, or a copy of the model whose bad state cannot be reached
in one step from the other states. In a copy, the symbol `= LITERAL` of a latch or input names the literal in the model,
as in the certificates of the hardware model checking competition; without symbols, the order counts. Without a file, the
program has no answer. Crisp ends its process group when the time is up, and when Crisp itself ends.

`thread` also limits how many obligations `vmc-check` checks at a time, and with it the memory that it needs, unless
`LEAN_NUM_THREADS` is set. `timeout` covers this search too, and `ram` is 8 GiB larger for it, because Lean reserves
address space. Bounded results, properties that are not safety properties after Crisp's conversion, event slots and
four-state values have no certificate. `certify on` requires `veval off`.

## RTL frontend and diagnostics

Verilog and SystemVerilog tasks default to `frontend slang` and `rtl-mode relaxed`
in `[options]`. Crisp's [Slang frontend](../src/slang-to-ebmc/README.md) accepts
selected compatibility extensions and can retry the whole design with native
EBMC for some unsupported constructs. Set `rtl-mode strict` to use the embedded
`slang-strict` frontend, which treats warnings as errors and disables those retries.

Set `frontend native` to select EBMC's legacy Verilog frontend. In relaxed mode
it goes straight to verification. In strict mode Crisp first runs standalone
slang to check the RTL. Only this combination needs the executable built by
`make slang` at `src/components/slang/build/bin/slang`. Set `CRISP_SLANG` to
override its path. BTOR2 and AIGER tasks bypass both RTL frontends.

## Optional components and tests

Run `make test` with Spot's `ltl2tgba` and Yices's `yices-smt2` on `PATH`.
Word-level SMT tasks (`level word`) use Yices. `mode kind`, `mode pdr` and temporal assumptions use Spot.

### Slang frontend and clock gates

Crisp passes the source files in order, along with the top, include directories
and defines. The build applies the compatibility patch to a separate slang checkout.
Run `make test-slang`
for the regression suite of the frontend and `make test-slang-unit` for its unit tests.

For a v1 clock gate contract, use the default frontend and set `clock-gate-contract FILE` in
`[options]`. Crisp resolves the file relative to the SALT file. EBMC checks
the clock connections and gate definitions, holds test enable low and
requires at least two low samples whenever reset is asserted. Append
`start-reset` to require reset in the initial state.

```text
[options]
frontend slang
clock-gate-contract gated.contract start-reset
mode bmc
depth 8
```

Omit `[design] reset` and keep `smart`, `veval` and `haggis` off. Contracts exclude
`mode compose` because cutting gates or their generated state can invalidate
the contract. See [the regression example](../tests/cases/clock-gate.salt).

### Clock selection and four-state values

With `frontend slang`, `mode bmc` and an explicit `depth`, the default
`multi-clock auto` counts cycles for a single clock. When Slang detects
independent clocks or both edges of a clock, depth counts event slots.
Other modes and BMC with an omitted depth keep cycle semantics.

Set `multi-clock off` to require a single clock. Set `multi-clock on` to
force event slots even for one clock, for example to check a reset pulse
between edges, or a `disable iff` that reads a register: with cycles, the
`slang` front end reports such an assertion as unsupported. Either model
supports `four-state on` (default `off`).

```text
[options]
frontend slang
mode bmc
depth 5
multi-clock auto
four-state on
```

In event mode, VCD time zero shows initial levels. Each subsequent tick
shows settled values, with edge names in comments.
With `four-state on`, storage retains X and Z and the VCD shows
them as `x` and `z`. See the [example tasks](../tests/cases/slang-semantics.salt).

The flags `--multi-clock` and `--four-state` enable the corresponding option
for all selected tasks, overriding an explicit `off`. For example, run
`crisp --multi-clock tests/cases/slang-semantics.salt implicit` to expose
a reset pulse between clock edges.

Event slots and four-state values require `frontend slang`, `mode bmc`, an
explicit `depth` and a single top in the `.v` or `.sv` sources. Use `level auto`
or `level word`. Keep SMART, veval and Haggis off. Model reset in RTL
and omit `[design] reset`, clock gate contracts, `undriven const`, and
per-signal undriven settings. The optional scalar lasso JSON format cannot
represent all event and four-state expressions. This does not affect VCDs.

### Mining assertions with MALT

Use `smart on` or `malt on` under `[options]` to run Rust MALT before checking the original
design. Both names control the same option, which defaults to off. Build with `make malt`
and put Verilator, Make and a C++ compiler on `PATH`. Run `make test-smart` to test the integration.

Crisp looks for `CRISP_MALT`, then `CRISP_SMART`, a sibling `malt`, `malt` on `PATH`, and
finally `dist/bin/malt` in the source tree. Both environment variables must point to a
binary supporting `malt mine`. Crisp supplies its own EBMC, the ordered sources, includes,
defines, clock and reset settings, thread count and task deadline. Specify `[design] top`
when the design has multiple roots.

The generated file at `crisp-out/<salt-name>[_<task>]/smart_assertion.sv` contains
the preprocessed design with assertions proved by k-induction. Use it as a standalone
design. Crisp checks the original sources independently.

### veval

Set `veval only` under `[options]` to lower
assertions and check their landing instances. `veval on` also checks remaining
assertions on the whole design after any Haggis checks. Crisp links veval into the checker.
Run `make test-veval` for the tests of veval.

### Haggis

Set `haggis on` in `[options]` to try interface contracts before whole-design
checking. Crisp skips Haggis when no assertions remain undecided. Protocol
v3 separates the design and pending properties (`problem`) from resource
limits and tool paths (`search`). Crisp tries to lower each property for an
instance hint even with `veval off`. With `veval on`, a local counterexample
can supply a VCD and its wrapper scope together.

When Verilator is available, Crisp spends up to 35% of the remaining time
(capped at 45 seconds) on constrained simulation. It supplies nonempty
VCD paths in `search.positive_traces.vcds` alongside the DUT `prefix` and
any inferred `reset`.
Failed simulation or skipped assumptions leave the request unchanged.
If Haggis rejects `positive_traces` as unknown, Crisp retries the original v3 request.

Haggis returns one plan or `unknown` with a reason per property. Exit 0
means all plans and exit 2 means at least one unknown. A malformed response,
missing or duplicate property, or inconsistent exit code fails the task.

Crisp validates each plan and runs Composer in-process on the original
design with the optional contract. Each obligation may use only earlier
obligations. The proof must establish the exact requested assertion. With
`certify on`, Crisp also checks the certificate with Lean's `vmc-check`.

With `haggis on`, the whole-design engine checks any property left open by
`unknown`, a failed obligation, or a failed certificate. It can prove or
refute the property under the task's own settings, including `undriven const`.
Use `haggis only` to report unresolved properties as unknown and stop.
All stages share the task timeout. At most one of `smart`, `veval` and
`haggis` may be set to `only`. Haggis defaults to `off` and supports single-clock RTL.
For example,

```ini
[options]
veval off
haggis on
certify on
```

Under `crisp-out/<salt-name>[_<task>]/haggis/`, `result.json` records the
plugin response. Crisp preserves `diagnostics.json` unchanged for inspection
without parsing it. Replay plan `i` with `crisp plans/<i>/proof.salt` from
that directory. See `compose-<i>/compose-report.md` for the obligations and
`compose-<i>/cert/` for certificate bundles. The task's progress file records
the final verdicts, including any whole-design checks.

Crisp looks for Haggis v3 at `CRISP_HAGGIS`, beside `crisp`, on `PATH`, then
in `dist/bin` under the parent of the binary directory. Run
`tests/cases/haggis.sh` to test the protocol with a mock executable.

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
