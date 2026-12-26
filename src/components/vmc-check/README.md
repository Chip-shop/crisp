# vmc-check

`vmc-check` is a formally verified Lean 4 certificate checker for hardware model checking (`vmc-bundle-v1`).

## Features

- Machine-checked soundness in Lean 4 (`leanprover/lean4:v4.37.1`): 1,323 zero-`sorry`, zero-`native_decide`, zero-custom-axiom theorems verified by `leanchecker`.
- Checks single-property safety proofs (inductive invariants and k-induction via streaming LRAT/BLRAT), AIGER counterexample witnesses, cone-of-influence (COI) reductions, compositional & circular (`strict_past`) assume-guarantee proofs, and placement-verified compositional fault blame (`compose-cex`).
- Bundle specification: see [BUNDLE_SPEC.md](BUNDLE_SPEC.md).

## Building

```bash
lake build
```

The standalone native executable is emitted at `.lake/build/bin/vmc-check`.
