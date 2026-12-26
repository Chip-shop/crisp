import VmcCheck.Coi
import Std.Data.HashMap

/-!
# Finding cone-of-influence reductions

Everything here is an *untrusted* search, checked by `VmcCheck.Coi`.

* `Aiger.reduce` computes a reduction.
* `CoiCert.derive` completes a certificate that only names the latches and inputs, which is what
  another tool's reduction usually comes with.  Structurally equal gates get the same entry, no
  matter how many copies either circuit has.
-/

namespace VmcCheck

/-- One plus the index of each variable in `vars`, `0` for the others. -/
def positions (n : Nat) (vars : Array Nat) : Array Nat :=
  (List.range vars.size).foldl (fun (t : Array Nat) i => t.setIfInBounds (vars.getD i 0) (i + 1))
    (Array.replicate n 0)

namespace Aiger

/-- Mark the variables on which `todo` depends, through gates and latches. -/
partial def markCone (a : Aiger) (gate latch : Array Nat) (seen : Array Bool) :
    List Nat → Array Bool
  | [] => seen
  | x :: todo =>
    if seen.getD x true then a.markCone gate latch seen todo
    else
      let seen := seen.setIfInBounds x true
      let g := gate.getD x 0
      let l := latch.getD x 0
      if g != 0 then
        let g := a.ands.getD (g - 1) default
        a.markCone gate latch seen (g.rhs0 / 2 :: g.rhs1 / 2 :: todo)
      else if l != 0 then a.markCone gate latch seen (a.latchNext (l - 1) / 2 :: todo)
      else a.markCone gate latch seen todo

/-- The variables on which each constraint depends directly or not, shared with the marked cone:
`seed` adds the constraints that touch the cone until nothing changes. -/
partial def seedCone (a : Aiger) (gate latch : Array Nat) (seen : Array Bool)
    (open_ : List (Nat × List Nat)) (kept : List Nat) : Array Bool × List Nat :=
  let (hit, rest) := open_.partition fun (_, sup) => sup.any fun x => x != 0 && seen.getD x false
  if hit.isEmpty then (seen, kept)
  else
    let seen := a.markCone gate latch seen (hit.map fun (l, _) => l / 2)
    a.seedCone gate latch seen rest (hit.map (·.1) ++ kept)

/-- The cone of the bad literals and the constraints, and its certificate.  With `seed`, constraints
that share no variable with the cone are dropped. -/
def reduce (a : Aiger) (seed : Bool) : Aiger × CoiCert := Id.run do
  let n := a.maxVar + 1
  let gate := positions n (a.ands.map (·.var))
  let latch := positions n (a.latches.map (·.var))
  let start := (Array.replicate n false).setIfInBounds 0 true
  let bads := a.badLits
  let mut seen := a.markCone gate latch start (bads.map (· / 2))
  let mut constraints := a.constraints.toList
  if seed then
    let support := constraints.map fun l =>
      let m := a.markCone gate latch start [l / 2]
      (l, (List.range n).filter fun x => m.getD x false)
    let (s, kept) := a.seedCone gate latch seen support []
    seen := s
    constraints := constraints.filter kept.contains
  else seen := a.markCone gate latch seen (constraints.map (· / 2))
  let keep := fun x => seen.getD x false
  let inputs := (Array.range a.numInputs).filter fun j => keep (a.inputVar j)
  let latches := (Array.range a.numLatches).filter fun j => keep (a.latchVar j)
  -- new numbers: inputs, latches, gates
  let mut lit : Array Nat := (Array.replicate n 0).setIfInBounds 0 1
  let mut next := 1
  for j in inputs do
    lit := lit.setIfInBounds (a.inputVar j) (2 * next + 1)
    next := next + 1
  for j in latches do
    lit := lit.setIfInBounds (a.latchVar j) (2 * next + 1)
    next := next + 1
  let mut ands : Array AndGate := #[]
  for i in a.topoOrder do
    let g := a.ands.getD i default
    if keep g.var then
      let of := fun (l : Nat) => lit.getD (l / 2) 0 - 1 + l % 2
      let x := of g.rhs0
      let y := of g.rhs1
      ands := ands.push ⟨next, max x y, min x y⟩
      lit := lit.setIfInBounds g.var (2 * next + 1)
      next := next + 1
  let of := fun (l : Nat) => lit.getD (l / 2) 0 - 1 + l % 2
  let red : Aiger :=
    { maxVar := next - 1
      inputs := inputs.map fun j => (lit.getD (a.inputVar j) 0) / 2
      latches := latches.map fun j => ⟨lit.getD (a.latchVar j) 0 / 2, of (a.latchNext j), a.latchInit j⟩
      outputs := #[]
      ands
      bads := (bads.map of).toArray
      constraints := (constraints.map of).toArray }
  return (red, { latch := latches, input := inputs, lit })

end Aiger

/-- The simplification of the conjunction of two literals, if there is one. -/
def simplify (x y : Nat) : Option Nat :=
  if x = 0 || y = 0 || x = neg y then some 0
  else if x = y || y = 1 then some x
  else if x = 1 then some y
  else none

/-- Structural classes: for each variable of `a` one plus a literal of `red`, equal for gates that
are equal up to `simplify`.  `start` has the entries of the sources and `gates` the known gates. -/
def classes (a : Aiger) (start : Array Nat) (gates : Std.HashMap (Nat × Nat) Nat) (add : Bool) :
    Array Nat × Std.HashMap (Nat × Nat) Nat := Id.run do
  let mut cls := start
  let mut gates := gates
  for i in a.topoOrder do
    let g := a.ands.getD i default
    let of := fun (l : Nat) =>
      let m := cls.getD (l / 2) 0
      if m = 0 then none else some (if l % 2 = 0 then m - 1 else neg (m - 1))
    if let (some x, some y) := (of g.rhs0, of g.rhs1) then
      let key := (max x y, min x y)
      let o := (simplify x y).orElse fun _ => gates[key]?
      if let some o := o then cls := cls.setIfInBounds g.var (o + 1)
      else if add then
        cls := cls.setIfInBounds g.var (2 * g.var + 1)
        gates := gates.insert key (2 * g.var)
  return (cls, gates)

/-- Complete a certificate that only has the places of the latches and inputs.  Each class of equal
gates of `red` is represented by its first one, and each gate of `full` by that of its class. -/
def CoiCert.derive (full red : Aiger) (c : CoiCert) : CoiCert :=
  let sources := fun (a : Aiger) (latch input : Nat → Nat) =>
    let t := (Array.replicate (a.maxVar + 1) 0).setIfInBounds 0 1
    let t := (List.range red.numInputs).foldl
      (fun (t : Array Nat) k => t.setIfInBounds (input k) (2 * red.inputVar k + 1)) t
    (List.range red.numLatches).foldl
      (fun (t : Array Nat) k => t.setIfInBounds (latch k) (2 * red.latchVar k + 1)) t
  let (rep, gates) := classes red (sources red red.latchVar red.inputVar) {} true
  let (lit, _) := classes full (sources full (full.latchVar <| c.latchAt ·)
    (full.inputVar <| c.inputAt ·)) gates false
  let copies := red.ands.any fun g => rep.getD g.var 0 != 2 * g.var + 1
  { c with lit, rep := if copies then rep else #[] }

end VmcCheck
