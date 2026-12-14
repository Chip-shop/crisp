# Spec 55 differential gate

Build the reference EBMC executable with `SLANG=1` at
[`9373f82e`][ebmc-revision]. Keep the manifest's origin commits available
in the EBMC Git checkout.
Install Python 3, `patch`,
`aigtoaig`, and ABC (`yosys-abc` by default). Run in the shared build scope:

```sh
python3 bench/slang-frontend/differential.py \
  --ebmc /path/to/ebmc/src/ebmc/ebmc --ebmc-repo /path/to/ebmc \
  --out experiment/spec55-slang-gate
```

The TSV records the M0 corpus, token controls, and M1 procedural, legacy event,
hierarchy, generate, loop, subroutine, array, memory, struct, union, enum,
four-state and driver cases. It records input origins and exact adaptations,
stages each input once for both frontends and records the ELF's SHA-256 for every command.
The gate compares names, flags, attached annotations, the module hierarchy,
RTL, property text, circuit equivalence and verdicts, and replays refutation
witnesses. A native parser `$source` record for a selected definition must
pair with a typed definition or with typed records at every instance of that
definition. The instance records and per-instance module records must match.
The empty-port control requires strict rejection, one relaxed warning per input,
an undriven data input and the same frame-zero refutation as native.
The mixed-signed generate case is a separate class (b) control pending E97.
At bound two the native frontend refutes the property and both slang modes
prove it. Once native also proves it, the row must pass the full strict gate
before it counts toward strict equality.
The E98 automatic-local row checks strict rejection and one relaxed retry.
Both native and relaxed must prove `follow` through bound 20 and refute
`stable` with adjacent samples where the output follows the changing input.
The row is excluded from the strict count.
The subroutine rows check argument binding, per-call values, generated
scopes, return order, bounded recursion and task copy-back. Early-return
recursion is checked separately through the bridge API. The native RTL
builder can overflow the stack on that form, including on a relaxed retry.
The memory cases check bounds, element and slice order, port connections,
initialization, partial writes and same-address collisions. Both single-port
priority claims must be refuted while the atomic-word property holds.
The dual-port row passes `--initial-zero` to both routes and both exports.
This narrows the initial state by zeroing both memory words and all history
registers. Addresses, enables and data remain free on both ports.
The aggregate cases check field order, overlapping views, partial updates
and enum identity. The cast regression must refute `main.wrong` with `en=1`.
The single-bit enum uses an explicit `[0:0]` range. Scalar enum printing
and malformed aggregate VCDs remain separate native diagnostics.
The driver rows check X/Z sampling, signed extension, conditional merging,
tristate release, both conflict outcomes and scalar inout aliases.
The charge-conflict row drives opposite values in frame zero. In frame one
both drivers release and the retained value must match the previous sample.
The two fixed-winner claims must each fail at that frame.
The policy rows compare sibling identities, read slices and per-cycle versus
constant behavior. Attribute cases check opposite global policies, free
initial values, disabled attributes and both anyseq/anyconst orders.
Enabled wire attributes remain separate diagnostics because standalone
native RTL display rejects their root-qualified overrides.
The first SVA rows cover module constraints, guarded procedural checks,
immediate and deferred final assertions, labels and generated names.
The same initialized register is checked with and without an assumption.
Nonempty assertion actions and ambiguous else branches remain guarded.
The sampling rows exercise a single positive edge, empty clocking blocks,
explicit and default disables, and two-state history. They compare the
first active sample after reset with an independently updated register.
Generated scopes with an inherited disable, resets changed on the sampling
edge and four-state history remain separate native diagnostics.
Only independently reviewed declaration shapes are pinned. Reachable anonymous AIGER
inputs can be paired by literal only when the exports are byte-identical.

Finite replay decodes fixed arrays of Boolean or binary vector elements
in EBMC storage order, with the first JSON word at the low end. It checks
the element count and widths. Array traces require concrete, in-range values for all consumed named
inputs and latches. Unused inputs such as an unsampled clock may be blank.
For each frame the checker tries at most eight reachable anonymous input
bits, requiring one choice to satisfy every constraint and the recorded
successor. A finite trace must fail the property at the final frame.
Larger searches, nested array witnesses and array lassos fail closed.

For driver witnesses the checker binds each reachable `convert::inputN`
to concrete HDL wire samples at the same variable-map literal. All aliases
must agree. The full map supplies widths, including constant bits.
A scalar `q::charge` latch may use an allowed reset at frame zero only.
Its next literal must be `q`, so each later frame holds the preceding sample.
For a lasso, consumed samples in the JSON prefix must match the VCD.
The bad output must hold at the JSON endpoint and the full VCD must
satisfy all transitions, constraints and loop closure, including charge.
Run the mutation tests with `python3 bench/slang-frontend/test_replay.py`.

For a constant-mode undriven wire the JSON and VCD expose the wire
while AIGER stores a hidden latch. Replay maps `x::undriven_N[k]` to
physical bit `N+k` of the same visible wire only when the variable map
gives both the same positive literal and the latch holds itself from a
free reset. Scalar names omit the bit index. The checker rejects gaps,
overlapping ranges and inconsistent samples. It requires concrete
values for the entire visible word and its aliases. ABC retains the
original latch labels.

Sampled history uses the exact `ebmc::$pastN@D` names from the variable
map. Each bit must match a zero-reset AIGER latch and its next literal,
including inversion. Deeper samples must follow the preceding depth
on the same lane. Word BMC omits this state, so replay computes it
from reset and the preceding frame. Instrumented runs must supply
every history word in JSON and matching updates in the VCD. EBMC emits
these internal updates without declarations. Only verified history
names and widths can identify them. Both modes check the original
bad frame against the printed certificate, subsequent transitions
and loop closure.

The bounded timing slice adds four direct cases and twelve monitor cases.
It checks coincident and next-cycle consequences, both orders of multiple
matches, delay ranges, zero-delay fusion and reset at and after a deadline.
Timed followed-by remains outside admission because the native evaluator
can refute a sequence before the last legal alternative.

The bounded sequence slice adds fifteen monitor cases and a direct
one-match guard. They distinguish consecutive, goto and nonconsecutive
repetition, shared or different endpoints, first matches and finite
strength. Reset probes using a different monitor representation remain
diagnostic. The checker and the declaration fingerprint are unchanged.

The named property and sequence cases use declarations without formal
arguments. Fourteen rows use direct exports and two use deterministic
monitors to check sequence endpoints. Calls stay in the declaring scope.
The cases check sibling and generate scopes, sampling events, disable
conditions and both assumed and restricted properties.

## Deterministic safety monitors

Use TSV mode `monitor` only for a flat safety case rejected by both raw
exporters on both frontends. The gate requires the same rejected property
or assumption, exact typed records and printed properties, and ABC on
the actual `--buechi --new-ic3 --aiger` exports. Assertion and constraint
labels must match the original items. New inputs and free resets fail.

The raw BMC20, induction and PDR checks remain. Only the specific
unsupported-property results from raw induction and PDR are permitted
alongside decisive word BMC and functional PDR. Each refutation must
replay at its own certified first bad frame with a complete loop when
present. Only omitted monitor state is reconstructed, using verified
resets and simultaneous AIGER transitions. The summary includes these
rows in the strict count and reports monitor rows separately. Each raw
unsupported property counts once per engine across the matched pair.

The temporal property slice checks Boolean composition, conditional
branches, ordered case items, bounded nexttime and interval deadlines,
abort guards and a negated assumption. Genuine liveness checks use
certified lassos separately. They do not contribute to the strict totals.
A later reported failure cannot replace an earlier monitor failure.

## Frozen assertion captures

Use TSV mode `capture` only for a flat model with one captured assertion
and an independent invariant. Both raw exporters must reject that assertion
by name. Induction and PDR must report their exact limitations for it and
prove the invariant. Word BMC20, functional PDR and both ABC comparisons
remain mandatory. Property selection and forced initial zero are excluded.

The only free state is the assertion's `::buechi_capture` word of one to
four bits. Every bit must be a self-loop used by that assertion alone.
Generated inputs for declaration wires must have exact aliases and no
fanout. Replay checks visible data and guards against the circuit, including
constant and inverted lanes. The witness must omit the capture word.

Replay tries every possible initial word, keeping it fixed for the whole
trace. Any failure before the certified endpoint rejects the trace, even if
another word fits the supplied monitor samples. At least one word must
explain the endpoint, all transitions and any loop closure. The summary
counts these strict rows separately as `capture_rows` and reports their
share of `raw_unsupported` as `capture_raw_unsupported`.

The sixteen local-capture cases keep the invariant active beside the
captured assertion. They distinguish initializer and match sampling,
overlapping attempts, arithmetic and slice values, absent matches, and
same-tick versus next-tick consequences. Multi-write and first-match
cases without supported model exports stay separate from these counts.

## Boolean cover evidence

Run the paired checker on `regression/slang/m2-items/cover.sv` from
[the pinned EBMC checkout][ebmc-revision]. Each output directory must
be new. The fixture contains two retained assertions, an assumption and
three labeled Boolean covers with explicit posedge events.

```sh
ebmc=/path/to/ebmc
for bound in 3 4; do
  python3 bench/slang-frontend/cover_evidence.py \
    --ebmc "$ebmc/src/ebmc/ebmc" \
    --source "$ebmc/regression/slang/m2-items/cover.sv" --bound "$bound" \
    --out "experiment/cover-$bound"
done
```

Both routes must hit `reach` at frame 2. The `later` cover misses through
bound 3 and hits at frame 4. The assumption blocks `blocked` at both bounds.

The command writes the original, the `assert property (... not strong(s))`
twin, their diff and the commands with executable hashes. Only assertion
names are selected for the original exports. The checker verifies every
assumption remains active and checks the AIGER bad and constraint names.
ABC compares the retained model with the same outputs on the twin.
Each hit requires both the original trace and the twin's independent
refutation to replay on the dual bad output at the same frame.
Every consumed value must be concrete. Finite VCD samples must match JSON,
and loop certificates must agree with the full waveform and the reported
endpoint. A miss holds only through the stated bound.

Without `--native-control`, both frontends must pass, including full typed
and printed comparisons and ABC on both models. Use `--native-control` only for
single-route diagnostics. The cover results stay separate from the TSV totals.
Delayed and pending sequences are outside this Boolean scope.
Run the failure controls with `python3 bench/slang-frontend/test_cover_evidence.py`.

[ebmc-revision]: https://github.com/Chip-shop/ebmc/commit/9373f82ea795e433fb3a859e06201a06d072c4d5
