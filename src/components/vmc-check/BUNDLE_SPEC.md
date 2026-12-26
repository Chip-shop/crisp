# Proof bundle format `vmc-bundle-v1`

A bundle is a directory that proves a safety property of one circuit from any number of module proofs.

```sh
vmc-check compose BUNDLE/manifest.json                # VERIFIED SAFE (exit 0) or REJECTED: reason (exit 1)
vmc-check obligations compose BUNDLE/manifest.json    # writes every proof obligation as a CNF file
vmc-check compose-cex BUNDLE/manifest.json WITNESS    # why the proof fails, see "Blame"
```

**What the verdict means.** `VERIFIED SAFE` says that the circuit in the file `top` is safe: no reachable
state and input that satisfies the constraints makes a bad literal true. Nothing else in the bundle is
trusted. A wrong module, wiring, hop or invariant can only lead to `REJECTED`.

## How to write a bundle

1. Write the circuits and `manifest.json`. No proofs are needed yet.
2. Run `vmc-check obligations compose manifest.json`. It writes `NAME.cnf` where `NAME.lrat` is expected.
3. Refute each CNF, for example with `cadical --lrat NAME.cnf NAME.lrat`. A satisfiable one means that this
   step of the argument is wrong.
4. Optionally add `sha256`. Delete the CNF files; the checker generates its own.

`e2e/scripts/bundle.py` does all of this, and `e2e/haggis_bundle.py` converts a Haggis certificate.

## Files

* **Circuits**: AIGER 1.9, binary (`.aig`) or ASCII. As usual, outputs are the bad literals if the file has no
  bad, constraint, justice or fairness section; otherwise only the bad section counts.
* **Proofs**: LRAT (`NAME.lrat`, `NAME.blrat`), or DRAT (`NAME.drat`, `NAME.drup`) at a higher checking cost.
  Text or binary, recognized by content. In LRAT, the numbers of added clauses must increase.
* **Names** are relative to the manifest. Absolute names and `..` are rejected.

## Manifest

A small three-stage ring, with long lists shortened:

```json
{
  "format": "vmc-bundle-v1",
  "top": "top.aig",
  "obligations": [
    { "id": "a", "hop": 0, "circuit": "a/circuit.aig", "proofs": "a",
      "latches": [28, 30, 32], "inputs": [2, 4, 6, 44, 46],
      "deps": [{ "id": "c", "kind": "strict_past" }], "now": [],
      "witness": { "k": 1 } }
  ],
  "lift": ["a", "b", "c"],
  "sha256": { "top.aig": "9f86d0..." }
}
```

| Field | | Meaning |
|---|---|---|
| `format` | required | `"vmc-bundle-v1"` |
| `top` | required | the circuit that the verdict is about |
| `coi` | optional | cone of influence of `top`, see below |
| `monitor` | optional | history variables, see below |
| `invariant` | optional | invariant of the host circuit; default: true |
| `proofs` | optional | directory of `lift` and, with `invariant`, `init` and `step`; default: `.` |
| `obligations` | required | the module obligations |
| `lift` | optional | names of the obligations that imply the top property; default: all |
| `sha256` | optional | file name to SHA-256; a listed file that differs is rejected |

Unknown fields are rejected. Files that `sha256` does not list are not compared.

### Obligations

| Field | | Meaning |
|---|---|---|
| `id` | required | unique name |
| `hop` | required | natural number, see "Dependencies" |
| `circuit` | required | the module `M`: its **constraints are its assumptions**, its **bad literals are false** is its guarantee |
| `latches` | required | for each latch of `M`, the host literal that it equals: a latch, a complemented latch, 0 or 1 |
| `inputs` | required | for each input of `M`, the host literal that drives it: any literal |
| `deps` | required | the guarantees that `M` uses, as `{ "id", "kind" }` |
| `now` | optional | indices (from 0) of the constraints that are also assumed in the current cycle; default: none |
| `witness` | optional | an invariant circuit `"inv.aig"`, or `{ "k": K }`, or `{ "k": K, "invariant": "inv.aig" }`; default: true |
| `proofs` | required | directory of the proofs of this obligation |
| `guarantee` | for a blame | the guarantee as host literals, all true. `compose` ignores it, see "Blame" |

An **invariant circuit** has no latches; its input `j` is latch `j` of the circuit it belongs to. The
invariant holds when all outputs are 1.

`M` need not be a piece of the top netlist. It may be synthesized on its own; `sim` proves that it fits. To
abstract a neighbour, leave it out and make the nets it drives inputs of `M`.

### Host literals and the monitor

Facts such as "at most four requests in flight" need registers that the design does not have:

```json
"monitor": { "circuit": "monitor.aig", "inputs": [2, 57, 1093] }
```

`inputs` gives the literal of `top` that drives each input of the monitor. The **host** is `top` plus the
monitor. All `latches` and `inputs` lists use its numbering: a literal of `top` keeps its number, and monitor
literal `l >= 2` becomes `l + 2 * M`, where `M` is the maximum variable index in the header of `top`. Host
latches are those of `top`, followed by those of the monitor. The monitor's outputs are ignored.

Monitors are proved to be conservative: the verdict is about `top` without the monitor.

### Cone of influence

If the proof is about a small part of a large circuit, a bundle can use the reduced circuit instead of `top`:

```json
"coi": { "circuit": "red.aig", "map": "coi.map" }
```

All other fields then refer to `red.aig`; replace "`top`" by it in the rest of this document. The verdict is
still about `top`. The map has these lines:

* `latches I0 I1 ...`: latch `k` of the reduced circuit is latch `Ik` of `top`, counted from 0.
* `inputs I0 I1 ...`: the same for the inputs.
* `nodes N0 N1 ...`, optional: for each variable of `top`, 0 if it is outside the cone, otherwise one plus the
  literal of the reduced circuit with the same value. Without this line, the checker searches the gates itself.
* `copies N0 N1 ...`, optional, only with `nodes`: for each variable of the reduced circuit, one plus the literal
  of the reduced circuit that represents it. `nodes` then names representatives only. This is needed if the
  reduced circuit has several copies of a gate. The checker verifies that the copies are equal.

The reduced circuit must have all bad literals of `top`, and the same gates, next-state functions and reset
values in their cone. It may leave out constraints, but not add any. `vmc-check coi-reduce top.aig DIR` writes
both files. So does `ebmc --new-ic3 --coi-seed --coi-cert-dir DIR` (or `--coi`), as `red.aig` and `coi.map`, with
`top` as `full.aig`. `e2e/scripts/coi_map.py` writes the map for the reduction of another tool.

## Dependencies

| `kind` | The guarantee may be used | Condition |
|---|---|---|
| `strict_past` | in all cycles before the current one | none; cycles are allowed |
| `same_cycle` | in those cycles and in the current one | `hop` of the used obligation is **strictly larger** |

Every use goes to an earlier cycle, or to the same cycle and a larger hop, so `(t, -hop)` decreases. This is
McMillan's rule. If the hop condition fails, the bundle is rejected even if every SAT proof is correct.

A constraint of `M` in cycle `t` falls into one of two groups:

* **listed in `now`**: assumed up to and including `t`. It must follow from the `same_cycle` guarantees.
* **not listed**: assumed only before `t`. It may use all guarantees in `deps`.

Constraints of `top` hold in every cycle, so a constraint of `M` that repeats one of them may be in `now`
without any dependency.

## Proof obligations

`Inv` is the host invariant and `C` the constraints of the host. "`M` driven" means that `M`'s latches and
inputs have the values given by `latches` and `inputs`. `G(d)` means that no bad literal of obligation `d`,
driven in the same way, is true.

In the directory of each obligation:

| Proof | Statement |
|---|---|
| `reset` | a reset state of the host is a reset state of `M` |
| `sim` | `Inv`, `C` and `G(d)` for **all** `d` in `deps` imply: all constraints of `M` hold, and the next state of `M` is the next state of the host |
| `now` | `Inv`, `C` and `G(d)` for the **same-cycle** `d` imply the constraints in `now` |
| `init`, `step` | the invariant in `witness` is inductive for `M` |
| `safe` | without `k`: the invariant and the constraints in `now` imply the guarantee |
| `base0` ... `base<K-1>`, `kstep` | with `k`: the guarantee is `K`-inductive |

In the top-level `proofs` directory:

| Proof | Statement |
|---|---|
| `init`, `step` | `Inv` is inductive for the host |
| `lift` | `Inv`, `C` and `G(d)` for all `d` in `lift` imply that no bad literal of `top` is true |

A proof file may be missing if its CNF contains the empty clause; this holds for `now` with an empty
`now` list and for `init` and `step` without an invariant.

## Blame

If an obligation cannot be proved, `compose-cex` checks an explanation. It needs no proofs in the bundle.

**What a blame means.** Every verdict is about `top`. The contract of an obligation is what the manifest says about nets of the
host: it *owns* the host latches in `latches`, it promises the literals in `guarantee`, and it may assume the
`guarantee` of each obligation in `deps`. A module violates its contract if there is a run of the host in which

* all gates and constraints of the host hold in every step,
* the latches that the module owns start in reset and follow the host; **all other latches are arbitrary** in every step,
  so that they stand for any environment,
* the assumed guarantees hold in all earlier steps, and those of `same_cycle` dependencies also in the last step,
* a literal in the module's own `guarantee` is false in the last step.

The module circuits of the bundle do not occur here. So a wrong circuit, for example one without its assumptions, cannot
cause a blame, with or without `sha256`. In addition, the circuit of the blamed module must fail in the same run.

**What must be right.** The manifest *is* the contract: whoever changes `deps`, `latches`, `guarantee` or the monitor asks
another question, and gets a right answer to that one. Every obligation needs the field `guarantee`, with literals of nets that
exist. If a guarantee is not a net of `top`, a monitor can compute it.

**Forms.** A witness is an AIGER witness: `1`, `b0`, the initial state, one line per step for the inputs, and `.`.

* `compose-cex manifest.json ID WITNESS` prints `VERIFIED BLAME ID` if the module violates its contract. The witness is a run of the
  host as described above. Its state has the latches that `ID` owns, in the order of the host. Each step has the inputs
  of the host, followed by the values of all other latches of the host, in the order of the host.
* `compose-cex manifest.json WITNESS`: the witness is an execution of `top` (with `coi`, of the reduced circuit).
  * `VERIFIED CEX`: `top` has a counterexample.
  * `VERIFIED BLAME ID in the design`: as above, and the violation happens in an execution of `top` in which all latches follow
    the design. In this execution no guarantee of any module fails in an earlier step.
  * `no blame: ...`: the counterexample is right, but does not single out a module. One reason is that several
    guarantees fail in the same step; a simpler execution often helps. Another is that a module does not fit
    the design, so that the fault is in the bundle.

A model checker for an obligation may leave its cut nets open, also those that the design computes from other nets. If
the design cannot produce the values that it found, the contract is too weak, but no module is to blame, and the answer is `REJECTED`.

With the field `coi`, the reduction is checked first, and all verdicts are about `top`, not about the reduced
circuit. The reduction must be exact: if it leaves out a constraint or adds a bad literal, or does not match `top`,
the answer is `REJECTED` for every witness, also in the form with `ID`. `compose` does accept a reduction that
leaves out constraints, because proofs carry over from it.

## From a Haggis certificate

| Haggis | Bundle |
|---|---|
| design, goal and reset assumption | `top.aig` |
| delayed signals and `cnt` ghosts in `haggis_mon.sv` | `monitor` |
| `[obligation gK]` with its `cut` list | one obligation; the cut nets are inputs of its circuit |
| facts in `held` | constraints, `strict_past` |
| facts in `now` | constraints listed in `now`, `same_cycle` |
| hop order | `hop`; smaller for the user than for the used fact |
| `contract` | not needed: the checker applies the rule itself |
| `close` | obligation `goal` with hop 0, and `"lift": ["goal"]` |

Two points need care:

* **Cut only the inputs of the block under proof.** After synthesis, an output of this block and an input of its
  neighbour are the same net, so cutting the neighbour's inputs also cuts the block itself.
* **Groups may use each other in the same cycle** although their facts do not. The converter then writes one
  obligation per fact.
