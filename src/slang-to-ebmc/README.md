# Slang front end for EBMC

This library parses and type checks SystemVerilog with slang v11 and gives EBMC the typed
result. It implements `typed_frontendt` (`verilog/typed_frontend.h` in hw-cbmc). A program
calls `slang_register_frontend()` before `ebmc_main()` or before it opens a resident session.

The top-level Makefile applies `slang-v11-plena.patch` to a copy of the slang submodule,
builds the library in `build/slang-to-ebmc`, and links it into `build/crisp` and
`build/ebmc-slang`. The latter is the EBMC command line with this front end:

```sh
build/ebmc-slang --frontend slang --top top --bound 20 design.sv
```

`make test-slang` runs the regression suite in `tests/slang`, and `make test-slang-unit` runs
`tests/unit/slang_hierarchy.cpp`.

## Options

Use `--frontend slang-strict` for strict diagnostics. Both modes accept `--clock-aliases` to
verify a single rising-edge clock domain through scalar connections. A Coral v1 contract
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

## Asynchronous resets

The front end assumes that asynchronous resets change only at clock edges. For a canonical
`always_ff` with a top-level reset input and constant nonblocking reset assignments, the
observable value is `rst ? R : q_reg` and the next state is `rst ? R : d` (with polarity
reversed for active-low reset). EBMC does not prove this timing assumption.
