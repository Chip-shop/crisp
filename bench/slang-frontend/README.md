# Spec 55 M0 differential gate

Build the reference EBMC executable with `SLANG=1` at
[`70ddf8ac`][ebmc-revision], the squash merge of EBMC #123.
The EBMC Git checkout must also contain the manifest's origin commit.
Install Python 3, `patch`,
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
Only independently reviewed declaration shapes are pinned. Reachable anonymous AIGER
inputs can be paired by literal only when the exports are byte-identical.

[ebmc-revision]: https://github.com/Chip-shop/ebmc/commit/70ddf8ac57dc5bbf64cd6813b2b140061337145d
