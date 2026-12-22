# veval source guide

veval lowers the SVA properties of a design to the module instances they are
about and writes one specification per instance. Crisp links it
(`src/check/lower.cpp`, spec 25) and solves the local checks with its own EBMC.
`src/check/ebmc.mk` lists the sources, and `make test-veval` runs the tests.

## Data flow

```
sources -> frontend/rtl      ElaboratedDesign: symbols, instances, transition relation
        -> frontend/sva      PropertySet: one SVA sentence per property
        -> lowering/LowerDesign.cpp
             connectivity/   InstanceEdge: what each port is bound to
             Symbolic/       aliases, bit layouts, combinational definitions
             propagation/    PropertyLanding: a property in an instance's names
             environment/    local premises, and which assumptions support them
        -> lowering/output   <module>_spec.sv
        -> Crisp's EBMC
```

## Files

| Place | What it does |
|---|---|
| `frontend/rtl/` | Elaborates the design with EBMC and `src/slang-to-ebmc`, see [Reading a design](#reading-a-design). `PortEquations.*` restores the whole-port equations that EBMC splits up. |
| `frontend/sva/` | `SourceProperties.*` turns the properties back from EBMC's form into the source's. `Properties.*` decides which properties veval can carry; `LocalVariables.*` handles property-local variables and `ClockSampling.*` the clock events. |
| `lowering/LowerDesign.*` | The steps from an elaborated design to its landings. |
| `lowering/connectivity/` | Port connections. |
| `lowering/Symbolic/` | Typed rewriting of expressions and properties. |
| `lowering/propagation/` | The route search, coverage, round-trip check and placement of a property. |
| `lowering/environment/` | Reset contracts, tie-offs, clamps, and the dependencies between assumed and asserted copies. |
| `lowering/output/`, `lowering/reports/` | Module specifications and routes. |
| `lowering/LandingSelection.h` | The order in which Crisp checks the landings of a property. |
| `util/process/`, `util/files/` | Child processes and digests, also used by Crisp's `run.cpp`; atomic files. |
| `util/verilog/` | Verilog printing. |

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
  must give back the source sentence. veval compares the sentence that it
  prints, not an automaton of it, so it needs no `ltl2tgba`.
- An assumption that EBMC cannot encode gets no landing. EBMC would refuse the
  whole product with it.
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
  Crisp checks the next ancestor. A local
  verdict is about the checked instance.
- CBMC expressions and interned names belong to one thread.
