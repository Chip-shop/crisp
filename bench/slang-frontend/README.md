# Spec 55 differential gate

Build the reference EBMC executable with `SLANG=1` at
[`08ac669d`][ebmc-revision], the squash merge of EBMC #125 and the EBMC
submodule pin. It includes E81.
The EBMC Git checkout must also contain the manifest's origin commit.
Install Python 3, `patch`,
`aigtoaig`, and ABC (`yosys-abc` by default). Run in the shared build scope:

```sh
python3 bench/slang-frontend/differential.py \
  --ebmc /path/to/ebmc/src/ebmc/ebmc --ebmc-repo /path/to/ebmc \
  --out experiment/spec55-slang-gate
```

The TSV records the M0 corpus, token controls, and the M1 procedural and legacy
event slices, including each input's origin and any exact adaptation. It stages
inputs and evidence in the output directory. Each command records the ELF's SHA-256.
The gate compares names, flags, attached annotations, RTL, property text,
circuit equivalence and verdicts, and replays refutation witnesses.
Only independently reviewed declaration shapes are pinned. Reachable anonymous AIGER
inputs can be paired by literal only when the exports are byte-identical.

[ebmc-revision]: https://github.com/Chip-shop/ebmc/commit/08ac669d14c726e40564a529bd6644811774a51d
