# Spec 55 M0 differential gate

Use one EBMC executable built with `SLANG=1` and an EBMC Git checkout
containing the manifest's origin commit. Install Python 3, `patch`,
`aigtoaig`, and ABC (`yosys-abc` by default). Run in the shared build scope:

```sh
python3 bench/slang-frontend/differential.py \
  --ebmc /path/to/ebmc/src/ebmc/ebmc --ebmc-repo /path/to/ebmc \
  --out experiment/spec55-m0-gate
```

The TSV records 30 regression inputs, their origin and any exact adaptation,
and two token controls. It stages inputs and writes evidence under the
output directory. Each command records the EBMC executable's SHA-256.
The gate compares names, flags, attached annotations, RTL, property text,
circuit equivalence and verdicts, and replays refutation witnesses.
Only independently reviewed declaration shapes are pinned.
