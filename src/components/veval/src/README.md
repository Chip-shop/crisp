# veval source guide

veval states the SVA properties of a design at the module instances they are
about, and writes one specification per instance. Crisp links it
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
             environment/    Premise: what the design guarantees to an instance
        -> lowering/output   <module>_spec.sv and LocalSpecProduct
        -> Crisp's EBMC
```

## Files

| Place | What it does |
|---|---|
| `frontend/rtl/` | Elaborates the design with EBMC and `src/slang-to-ebmc`, see [Reading a design](#reading-a-design). `PortEquations.*` restores the whole-port equations that EBMC splits up. |
| `frontend/sva/` | `SourceProperties.*` turns the properties back from EBMC's form into the source's. `Properties.*` decides which of them veval can state; `LocalVariables.*` handles property-local variables and `ClockSampling.*` the clock events. |
| `lowering/LowerDesign.*` | The steps from an elaborated design to its landings and premises. |
| `lowering/connectivity/` | Port connections, and signals that the design drives from outside their instance. |
| `lowering/Symbolic/` | Typed rewriting of sentences, and the inverse for the round trip. |
| `lowering/propagation/` | The search for landings, the round-trip check, and the choice of the landings to check. |
| `lowering/environment/` | Reset contracts and clamps. |
| `lowering/output/` | `PrintLanding.*` writes a sentence as SystemVerilog, and `WriteLocalSpecs.*` the file around it. |
| `lowering/LandingSelection.h` | The order in which Crisp checks the landings of a property. |
| `util/process/`, `util/files/` | Child processes and digests, for Crisp's `run.cpp`. |
| `util/verilog/` | Verilog printing of expressions, types and functions. |

## Reading a design

`ElaboratedDesign::elaborate()` uses EBMC's own symbol table and transition
relation. `ElaborateOptions::frontend` (Crisp: `frontend`) selects `slang`,
`slang-strict` or `native`.

With Slang, veval reads the design natively instead if Slang refuses it, finds
several clocks, or leaves a property unsupported. Only the instances, the port
bindings and the property texts come from that reading. Crisp still checks
every product with the task's own front end, so a design that Slang refuses
gets no verdict from it.

A value that Slang leaves open (an X in the source) is free. `$past`, `/` and
`%` are printed without their free case, because the reader of the product adds
it again. A property with any other free value gets no landing.

## Rules to keep

- A landing with a `refusal` is never asserted or assumed. Without one, all
  signals of the property arrived, undoing every step gives back the source
  sentence, and the sentence has a SystemVerilog text. veval compares the
  sentence that it prints, not an automaton of it, so it needs no `ltl2tgba`.
- An assumption that EBMC cannot encode gets no landing. EBMC would refuse the
  whole product with it.
- An assumption that is missing at a checked instance is reported with the
  verdict. Leaving it out is sound, but a counterexample may then be false.
- A reset contract is an assumption whose label starts with `reset_contract`. It
  holds in the initial state only: later the reset is free, unless the task has
  `[design] reset`. It never becomes an always-assumption.
- A product is sampled at the port on the net of the properties' clock. A port
  on another net, such as a gated clock, is not that clock, whatever its name.
  Without such a port the wrapper has a clock of its own.
- An abort guard may be dropped only from an assertion. The copy is stronger,
  so its counterexample needs a check at an ancestor.
- An instance has no local check if the design drives one of its signals from
  outside, other than through a port. Alone, that signal would keep its value.
- A local check takes every input as 0 or 1. X that the design sends into an
  instance is not modeled there: `x ^ x` is 0 in the check, but X in the design.
- Expanding a definition stops at registers and at signals the instance can
  observe. It never uses a sibling's logic or the target's own.
- When several inputs are bound to one parent signal, an assumption gets one
  copy for each input. The copies do not say that the inputs are equal.
- An assertion follows the only child that has it whole. It stops where several
  children have it, or where nothing inside drives its signals.
- The deepest landing is checked first. After a counterexample, Crisp checks
  the next ancestor. A local verdict is about the checked instance.
- The `.sv` files are evidence for a reader. Crisp uses the `LocalSpecProduct`
  that comes with each file and does not parse its comments.
- CBMC expressions and interned names belong to one thread.
