# Spec 55 differential gate

Build the reference EBMC executable with `SLANG=1` at
[`719bd535`][ebmc-revision]. Keep the manifest's origin commits available
in the EBMC Git checkout.
Install Python 3, `patch`,
`aigtoaig`, and ABC (`yosys-abc` by default). Run in the shared build scope:

```sh
python3 bench/slang-frontend/differential.py \
  --ebmc /path/to/ebmc/src/ebmc/ebmc --ebmc-repo /path/to/ebmc \
  --out experiment/spec55-slang-gate
```

The TSV records the M0 corpus, token controls, and M1 procedural, legacy event,
hierarchy, generate and loop cases, including each input's origin and exact adaptations. It stages
inputs and evidence in the output directory. Each command records the ELF's SHA-256.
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
It measures native parity only and is excluded from the strict count.
Only independently reviewed declaration shapes are pinned. Reachable anonymous AIGER
inputs can be paired by literal only when the exports are byte-identical.

[ebmc-revision]: https://github.com/Chip-shop/ebmc/commit/719bd5351208f7ce8e8e4f8093a1b82f0878b040
