# veval source guide

veval lowers the SVA properties of a design to the module instances they are
about, writes one specification per instance, and can check those
specifications with SymbiYosys (SBY).

It has two users:

- **Crisp** links the lowering (`src/check/lower.cpp`, spec 25) and solves the
  local checks with its own EBMC. `src/check/ebmc.mk` lists the files it needs.
- **The `veval` command** adds the saved lowering bundles and the SBY checks.
  `CMakeLists.txt` builds it.

## Data flow

```
sources -> frontend/rtl      ElaboratedDesign: symbols, instances, transition relation
        -> frontend/sva      MonitorSet: one violation monitor per property
        -> lowering/LowerDesign.cpp
             connectivity/   InstanceEdge: what each port is bound to
             Symbolic/       aliases, bit layouts, combinational definitions
             propagation/    PropertyLanding: a property in an instance's names
             environment/    local premises, and which assumptions support them
        -> lowering/output   <module>_spec.sv
        -> Crisp's EBMC, or check/ and util/sby for `veval check`
```

## Files

| Place | What it does |
|---|---|
| `main.cpp` | Dispatches the commands. |
| `frontend/input/` | Splits the specification wrapper from the design; `freex` makes X literals free inputs. |
| `frontend/rtl/` | Elaborates the design with EBMC and `src/slang-to-ebmc`, see [Reading a design](#reading-a-design). `PortEquations.*` restores the whole-port equations that EBMC splits up. |
| `frontend/sva/` | `SourceProperties.*` turns the properties back from EBMC's form into the source's. Clock events, property-local variables, monitors, and determinized safety monitors. `CompileSvaMonitor.cpp` is the program that prints a monitor as Verilog for SBY. |
| `lowering/LowerDesign.*` | The steps from an elaborated design to its landings, shared by Crisp and the command. |
| `lowering/RunLowering.cpp`, `LoweringStore.*` | The `transport` command, and saved bundles for `lower` and `check`. |
| `lowering/connectivity/` | Port connections; signal reachability for the `reach` command. |
| `lowering/Symbolic/` | Typed rewriting of expressions and monitors. |
| `lowering/propagation/` | The route search, coverage, round-trip check and placement of a property. |
| `lowering/environment/` | Reset contracts, tie-offs, clamps, and the dependencies between assumed and asserted copies. |
| `lowering/output/`, `lowering/reports/` | Module specifications, notes, and graph, reach and verdict reports. |
| `check/prepare/` | Jobs from a lowering: engine options, schema, constants, environment audit. |
| `check/run/` | Selects, runs and reports checks. `LandingSelection.h` is shared with Crisp. |
| `util/cli/` | Command line, settings file and SBY task input. |
| `util/database/` | JSON, SQLite records and saved verdicts. |
| `util/process/` | Child processes, process groups, limits and cancellation. |
| `util/sby/`, `util/yosys/` | SBY harnesses, runs and traces; the Yosys passes they load. |
| `util/task/`, `util/files/`, `util/verilog/` | Task state and metadata; atomic files and digests; Verilog printing. |

## Reading a design

`ElaboratedDesign::elaborate()` uses EBMC's own symbol table and transition
relation. `--frontend` (Crisp: `frontend`) selects `slang`, `slang-strict` or
`native`.

With Slang, veval reads the design natively instead if Slang refuses it, finds
several clocks, or leaves a property unsupported. Only the instances, the port
bindings and the property texts come from that reading. Crisp still checks
every product with the task's own front end, so a design that Slang refuses
gets no verdict from it.

A value that Slang leaves open (an X in the source) is free. `$past`, `/` and
`%` are printed without their free case, because the reader of the product adds
it again. A property with any other free value gets no landing.

## Rules to keep

- A landing is a proof obligation or an assumption only if `isExact()` or
  `usableAsAssumption()` says so. Both need the round trip: undoing every hop
  must give back the source property.
- A partial landing is a weaker constraint. It never proves its source.
- A reset contract holds in the initial state only. It never becomes an
  always-assumption.
- An abort guard may be dropped only from an assertion. The copy is stronger,
  so its counterexample needs a check at an ancestor.
- Expanding a definition stops at registers and at signals the instance can
  observe. It never uses a sibling's logic or the target's own.
- When several inputs are bound to one parent signal, an assumption gets one
  copy for each input. The copies do not say that the inputs are equal.
- The deepest landing of each branch is checked first. After a counterexample,
  Crisp and `veval check --strategy auto` check the next ancestor. A local
  verdict is about the checked instance.
- CBMC expressions and interned names belong to one thread. `-j` is accepted
  for old scripts and has no effect.
