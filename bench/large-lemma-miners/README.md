# Large Lemma Miners inputs

This generator prepares local Crisp inputs for the 109-task Large Lemma
Miners benchmark at commit `f836890624421c9a7a19bee7048142edb35fd5ef`.
The benchmark checkout is read-only and is not distributed here. Input
copies belong in private work directories, not this repository.

```sh
python3 -I bench/large-lemma-miners/generate.py \
  /absolute/path/to/large_lemma_miners /absolute/path/to/new/input-directory
```

The generator writes a manifest with the top, sampled clock, reset rule,
and a reason for each skipped file. In each admitted copy it inserts
`assert property(prop);` after the last `endproperty`. If the paper's
reset regex matches, the Salt task uses `reset rst high`. The source
retains its clock and reset signals. Direct EBMC on the current pin
requires a qualified reset argument, such as `--reset main.rst`.

Each Salt file contains the E1, E2, E3 and E3b task settings. E2 kind
starts at depth 1; the evaluator must run separate instances at depths
1, 2, 4, … within one time budget. E3b needs a separate work-dir copy
seeded with only independently proved, unbounded SMART lemmas. The
generator alone does not add lemmas. Use `--timeout 3600` only for the
hard-set follow-up. Scope limits and the shared build lock are supplied
by the worker that invokes Crisp.
