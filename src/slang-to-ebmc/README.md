# Slang front end for EBMC

This library parses and type checks SystemVerilog with slang v11 and gives EBMC the typed
result. It implements `typed_frontendt` (`verilog/typed_frontend.h` in hw-cbmc). A program
calls `slang_register_frontend()` before `ebmc_main()` or before it opens a resident session.

Crisp uses this library by default for RTL in `.salt` tasks (`frontend slang`).
Set `frontend native` in `[options]` to select EBMC's legacy Verilog frontend.

The top-level Makefile applies `slang-v11-compat.patch` to a copy of the slang submodule,
builds the library in `build/slang-to-ebmc`, and links it into `build/crisp` and
`build/ebmc-slang`. The latter is the EBMC command line with this front end:

```sh
build/ebmc-slang --frontend slang --top top --bound 20 design.sv
```

`make test-slang` runs the regression suite in `tests/slang`, and `make test-slang-unit` runs
`tests/unit/slang_hierarchy.cpp`.

## Options

Use `--frontend slang-strict` for strict diagnostics. Both modes accept `--clock-aliases` to
verify a single rising-edge clock domain through scalar connections. Clock gate contracts
start with `w4-env1-env2.v1`. Older files may add a project prefix followed by a hyphen. A contract
implies alias checking and constrains test enable low and reset assertions to at least two
low samples. Add `--clock-gate-start-reset` to require reset at the first sample. Omit
`--reset`, `--cutpoint` and `-p` when using a contract.

```sh
cd tests/slang/clock-contract
../../../build/ebmc-slang --frontend slang --top gated --clock-gate-contract gated.contract \
  --clock-gate-start-reset --bound 8 --property gated.p_initial_two gated.sv
```

Use `--assert-diagnostic-tasks warning,error` to check procedural calls as assertions. Select
either name or both. This option and `--ignore-diagnostic-tasks` discard informational and
unselected warning messages while preserving supported argument writes. An unselected
procedural error is rejected.

Slang evaluates `real` and `realtime` parameters at elaboration. Their values can
determine integral constants, widths and generate branches. Runtime real operands and
storage remain unsupported.

## Simulation constructs

A cycle model has no simulation time, end or output. The front end treats the constructs that
real designs and `prim_assert.sv` use as follows:

| Construct | Lowering |
|---|---|
| `else $error`, `else $fatal` and other reports in an assertion action | The assertion is checked; its message is dropped |
| `$display`, `$fdisplay`, `$info`, `$sformat` into a local string | Dropped, if no argument has an effect |
| `always @(posedge clk)` or `final` that only displays | Dropped, with a `slang [widening]` notice |
| `$warning`, `$error`, `$fatal` in RTL; `final` with a check | Not checked: a `slang [omission]` warning, rejected by `slang-strict` |
| `initial begin #1ps; assert (P); end` | `P` must hold in every state |
| `$isunknown(e)` | `0` for a two-valued type; free in RTL and unsupported in a property for a four-valued one |
| `$value$plusargs(s, v)` in an `initial` block | `v` gets a free value: a `slang [omission]` warning, rejected by `slang-strict` |

## Asynchronous resets

The front end assumes that asynchronous resets change only at clock edges. For a canonical
`always_ff` with a top-level reset input and constant nonblocking reset assignments, the
observable value is `rst ? R : q_reg` and the next state is `rst ? R : d` (with polarity
reversed for active-low reset). EBMC does not prove this timing assumption. It also covers a
reset that logic derives from top-level inputs, such as `rst_ni & ~testmode_i`.
With a single reset arm, a constant assignment can reset several whole registers
at once, as in `{head, tail} <= '0`.

For multiple asynchronous resets, the cycle model follows level-sensitive hardware
synthesis semantics (`DFFSR`) on both gated and ungated clocks. The first active reset
in the `if`/`else if` chain determines the register value.

The logic may also read one register bit, as behind a reset synchronizer: the bit changes once
after a clock edge. As with several inputs, the front end assumes that it changes together with
the inputs. Two bits, or a bit that shares its reset with the logic, can cause a glitch between
two edges in any case, so such a reset is rejected. So is a reset that reads its own register.

Each always_ff process may reset its own static part of an array, such as `mem[i][j]` or
`q[7:4]`. In cycle mode, an `always_comb` block can drive a separate, statically indexed
element when its bits are disjoint from every reset target. A part that is reset to `'x`
gets a free value while the reset is active, and X with `--four-state`.

## Clock gates

The clock audit follows a gated clock through the usual latch-based cell to the clock input:

```systemverilog
always_latch if (!clk_i) en_latch = en_i | test_en_i;
assign clk_o = en_latch & clk_i;
```

The front end assumes that the clock is low before its first edge and that `en_i` settles
while it is low. The latch is then transparent in every frame, and the value of a gated clock
in the model is its enable. An `always_ff` on it runs if the enable or an asynchronous reset is
active, and an assertion on it holds in the cycles that the gate passes.

A lower-priority reset that remains active takes effect as soon as all higher-priority
resets are released, even while the gate is closed.

- A gate without the latch, with a latch that is open while the clock is high, or on a second
  clock is rejected. So is a gated clock that is read as data, or used on its falling edge.
- The native front end never retries a design with a clock gate or `$value$plusargs`. It ignores
  both.

### Assertions on a gated clock

The binary cycle model uses the audited gate enable, including parent gates, or
the effective enable from a clock contract. Attempts start only on enabled edges.
Each finite match path has a Boolean stage for each delay. Initially all stages
are false. On a root cycle a stage takes the following value, in priority order.

1. A true `disable iff` clears it even if the gate is closed.
2. An enabled edge advances the previous prefix if its test passed.
3. Otherwise it keeps its value.

An implication launches its consequent at every matching endpoint, or one
enabled edge later for `|=>`. A weak sequence fails when its last alternative
dies. A cover needs a completed match. A permanently stopped clock cannot
complete a pending cover or violate a weak next-edge obligation. Strong next
and strong until require progress unless disabled. No fairness is assumed.

| Form | Supported fragment |
|---|---|
| Finite sequences | Nonempty bounded `##n`, `##[m:n]`, consecutive `[*n]` and `[*m:n]`, sequence `and` and `or` via EBMC's finite matcher. Outer `intersect`, `within`, `throughout` and `first_match` are supported. |
| Properties | One `\|->` or `\|=>` with a finite antecedent, a finite sequence as a property, and `#-#` or `#=#` with a Boolean consequent. Covers accept finite matches, without vacuous implication hits. |
| Temporal operators | Boolean operands of `nexttime`, `nexttime[n]`, `always`, `until`, `s_nexttime`, `s_eventually` and `s_until`. The last five are module-level checks. Closed cycles satisfy the waiting condition and cannot supply a matching tick. |
| History | `$past` (including a sample gate), `$rose`, `$fell`, `$stable` and `$changed` use enabled history independent of disable. Cold samples use declaration defaults. An unknown default needs a proven warm read or a known first comparison with a binary input. A one-tick call also has warm history if the initial reset disables the first attempt. Slang follows a one-bit top input (e.g. `--reset !top.rst_n`) through scalar input bindings, including inversions and bound monitors. The disable condition or one `\|\|` or `\|` alternative must evaluate true using only known reset levels and constants. Injected properties reuse these levels on a verified clock. Crisp protects the bindings used by such samples from cuts. Standalone `--cutpoint` disables this optimization. |
| Sites | Module assertions, assumptions and property covers, and unguarded concurrent statements in a single-edge process or an explicitly clocked property in `always_comb`. Conditional procedural sites are limited to single predicates. |
| Disable | A steady input expression, including a default disable. Gated monitors cannot use register-driven disable because their stage updates precede EBMC's property settling pass. |

Mixed or nested events, named instances, local captures, unbounded delays or
repetitions, repetitions with branching operands and unsupported compositions
are rejected. The existing expansion checks apply before matching. The gated
monitor also limits the total path lengths and first-match guards to 4096
terms and the expanded history to 4096 stages per property. It requires
initialization and an uncut design.

Use word-level `--bound` for strong liveness. IC3 and k-induction reject the
generated strong until, even with `--buechi`. The regression in
`tests/slang/clock-equivalence.py` compares cycle verdicts to an explicit
low-phase gate in event slots. Data must hold across the rising edge for this
comparison. For operators outside the slot grammar, the reference spells out
equivalent tests on the fixture's four enabled edges and checks progress at
the terminal state.

## Source files

Data flows from the driver to the module lowering, which calls the others:

```text
elaborate()                 parse, elaborate and analyze with slang; report diagnostics
  audit_clock_domains()     one clock: one frame per clock cycle; several: event slots
  check_assertion_bindings()
  loweringt::run()
    index_design()          scan the design once for clocks, resets and calls
    build_index()           declare the selected symbols
    lower_modules()         lower the items of each module
      statement_lowerert    processes, functions and tasks
      sva_lowerert          assertions, sequences and properties
      expr_lowerert         expressions, called by all of the above
      type_lowerert         types and constants
  verilog_elaborationt      symbol table and semantics, the result for EBMC
```

| File | Contents |
|---|---|
| `slang_frontend.h/.cpp`, `slang_options.h`, `main.cpp` | Registration, options, `ebmc-slang` |
| `slang_driver.cpp` | `elaborate()`: slang options, clock mode, diagnostics, retry with the native front end |
| `slang_context.h` | Types and state that all parts share |
| `slang_index.h/.cpp` | Whole-design facts in `indexed_designt` and query-local declarations in `declaration_scratcht` |
| `slang_cone.cpp` | Per-instance connectivity, property roots and demand-driven driver selection |
| `slang_lowering.h` | `loweringt` (modules) and `statement_lowerert` (processes) |
| `slang_module.cpp` | Ports, nets, parameters, instances, primitives, async-reset and latch declarations |
| `slang_stmt.cpp`, `slang_subroutine.cpp` | Statements, loops, latches and initial blocks; functions and tasks |
| `slang_expr.h`, `slang_types.cpp`, `slang_expr.cpp` | Types; expressions by operator family, then sampled values |
| `slang_sva.h`, `slang_sva_stmt.cpp` | Assertion statements and sequences, in cycles (`property_condition`) or event slots (`clocked_predicate`) |
| `slang_assertions.cpp` | Named sequences and properties, assertion bindings |
| `slang_temporal.cpp`, `slang_sva_cost.h` | Property operators, limits on their expansion, the clock audit |
| `slang_clock.h`, `slang_clock_alias.cpp`, `slang_clock_contract.cpp`, `slang_clock_gate.cpp` | Clock aliases, contracts and gated assertion monitors |
| `slang_inject.cpp` | Properties added to an open session |
| `slang_diagnostics.cpp` | Diagnostic system tasks |

## Invariants

A change to the lowering must keep these:

- **Nothing is dropped silently.** Code that cannot be lowered exactly throws a `lowering_gapt`
  through `gap()` or `timing_gap()`. `recovery.widen()` records a construct that only the
  two-valued cycle model accepts, and `recovery.omissions` a check that is left out. Both are
  reported there, and rejected with event slots or `--four-state`.
- **The native front end never retries a timing gap.** It ignores the edges of processes. A gap
  about a clock, a reset or a sampling event must use `timing_gap()`.
- **One frame per cycle requires one clock.** Every sampling event is proven to be the same edge
  of one top-level input, except for the asynchronous resets and clock gates above. Otherwise
  the design uses event slots, or is rejected. `indexed_designt::canonical()` returns null for a
  gated clock, so that a caller which does not know about gates fails.
- **`disable iff` reads the values after the clock edge** (1800-2017 16.12), but the body those
  before it. In the binary cycle model, EBMC's `settle_disable_iff` (1f25b0c4) builds
  post-edge wires from the register update equations, including on the first edge.
  Inputs hold through the edge. The body still sees the pre-edge register and the
  usual asynchronous reset mask. No next-frame input enters the property.
  In the binary single-clock model a module assertion can read a register in
  another instance, directly or through input and output connections. The
  driver check follows the actual instance, including generated scopes, and
  stops at nonblocking updates on the shared edge. Asynchronous resets must
  come from steady inputs. Wire initializers, continuous assignments and
  single-assignment `always_comb` blocks must form an acyclic cone. Each bit
  read needs one driver. Disjoint constant bit and range writes are allowed.
  Blocking register writes, latches, ambiguous connections and cutpoints
  remain unsupported. This proof does not apply to four-state, clock-alias
  or gated-clock lowering, or to expressions outside a settled disable node.
  EBMC checks the flattened system independently. Additional wire constraints
  can still make a property unsupported. For a multicycle attempt EBMC
  requires a disjunction of input-only and state-only terms, since
  changed inputs can abort an old attempt before the next update. Mixed sampled
  and register controls can also be unsupported. Use `--buechi` for temporal
  checks with induction or IC3. Event slots additionally model changes between
  edges, including reset pulses outside the cycle timing assumptions.
- **Declare, then lower.** A resident cone borrows the immutable `indexed_designt` from
  `open_lazy()`. Each call to `lower()` owns its declarations and reset view. Diagnostic
  callbacks can re-enter lowering. Run parallel solvers in separate processes because
  EBMC shares a string table and reference counts across threads.
- **Discovery includes every assumption.** An empty property list with `predicate_only`
  selects every check. For an unfiltered listing only the assumption ledger needs
  settled disable conditions. A solving query retains all selected disable drivers.
  Procedural checks retain their containing process. Reaching an opaque instance
  requires full Slang lowering.
- **Slang decides types and widths.** Conversions come from the elaborated tree.
- **X is explicit.** Without `--four-state`, a read that can return X is marked with
  `set_free_x_read()` and gets a free value, and so does each X or Z bit of a parameter or enumerator.
  With it, X and Z are kept. Native EBMC proves `!$isunknown(q)` for any `q`, so a design with such a
  check is never retried there.
- **Sequences expand to at most 4096 terms.** The checks in `slang_temporal.cpp` and
  `slang_sva_stmt.cpp` share `sequence_costt`, and run before a sequence is expanded.
