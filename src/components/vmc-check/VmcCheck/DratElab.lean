import VmcCheck.Stream
import Std.Data.HashMap

/-!
# DRAT proofs

`elaborate` is an *untrusted* search: it replays a DRAT proof with two-watched-literal unit
propagation and records which clauses it used, producing LRAT steps for the verified checker in
`VmcCheck.Lrat`.  Nothing is proved about it and nothing needs to be: `checkUnsat_sound` holds for
any output, and a wrong hint list can only cause a rejection.
-/

namespace VmcCheck

/-- One line of a DRAT proof. -/
inductive DratStep where
  | add (c : Clause)
  | del (c : Clause)
deriving Repr, Inhabited, DecidableEq

/-- A refutation, with or without propagation hints. -/
inductive UnsatProof where
  /-- LRAT, with dense indices. -/
  | lrat (steps : List LratStep)
  | drat (steps : List DratStep)
  /-- The bytes of an LRAT file, text or binary, for the streaming checker. -/
  | file (text : Bool) (bytes : ByteArray)
deriving Inhabited

namespace Elab

/-- Propagation state.  `value[l] = 1` when literal `l` is true.  `reason[x]` is one plus the
index of the clause that forced variable `x` (`0` for assumptions).  Variables on the first
`level0` trail entries are permanently assigned, and their reason is a unit clause.  Watched
literals are the first two of a clause; `clauses` follows the dense numbering of `LratStep`. -/
structure State where
  clauses : Array (Array Nat)
  watch : Array (Array Nat)
  value : Array UInt8
  reason : Array Nat
  permanent : Array Bool
  seen : Array Bool
  trail : Array Nat := #[]
  level0 : Nat := 0
  qhead : Nat := 0
  index : Std.HashMap (List Nat) (List Nat) := {}
  conflict : Option Nat := none
  out : Array LratStep := #[]
  done : Bool := false

namespace State

@[inline] def isTrue (s : State) (l : Nat) : Bool := s.value.getD l 0 == 1
@[inline] def isFalse (s : State) (l : Nat) : Bool := s.value.getD (neg l) 0 == 1

def assign (s : State) (l r : Nat) : State :=
  { s with
    value := s.value.setIfInBounds l 1
    reason := s.reason.setIfInBounds (l / 2) r
    trail := s.trail.push l }

/-- Visit the clauses that watched the now false literal `f`. -/
def visit (f : Nat) (ws : Array Nat) (s : State) : State := Id.run do
  let mut s := s
  let mut kept : Array Nat := #[]
  for c in ws do
    if s.conflict.isSome then
      kept := kept.push c
    else
      let mut cl := s.clauses.getD c #[]
      if cl.size < 2 then continue -- deleted
      s := { s with clauses := s.clauses.setIfInBounds c #[] }
      if cl.getD 0 0 == f then cl := cl.swapIfInBounds 0 1
      let other := cl.getD 0 0
      if s.isTrue other then
        kept := kept.push c
      else
        let mut found := 0
        for k in [2:cl.size] do
          if !s.isFalse (cl.getD k 0) then
            found := k
            break
        if found != 0 then
          cl := cl.swapIfInBounds 1 found
          s := { s with watch := s.watch.modify (cl.getD 1 0) (·.push c) }
        else
          kept := kept.push c
          if s.isFalse other then s := { s with conflict := some c }
          else s := s.assign other (c + 1)
      s := { s with clauses := s.clauses.setIfInBounds c cl }
  return { s with watch := s.watch.modify f (kept ++ ·) }

/-- Unit propagation to fixpoint or conflict; each literal is dequeued at most once. -/
def propagate (s : State) : State := Id.run do
  let mut s := s
  for _ in [0:s.value.size + 1] do
    if s.conflict.isSome || s.trail.size ≤ s.qhead then break
    let f := neg (s.trail.getD s.qhead 0)
    let ws := s.watch.getD f #[]
    s := { s with qhead := s.qhead + 1, watch := s.watch.setIfInBounds f #[] }
    s := s.visit f ws
  return s

/-- Clauses needed to refute the current assignment, in propagation order, given that clause `c`
is conflicting (or forces `skip`). -/
def explain (s : State) (c : Nat) (skip : Nat) : State × List Nat := Id.run do
  let mut s := s
  let mut units : List Nat := []
  let mut hints : List Nat := [c]
  let mut touched : List Nat := []
  let mut todo : Array Nat := s.clauses.getD c #[]
  for i in [0:s.trail.size - s.level0 + 1] do
    for l in todo do
      let x := l / 2
      if l != skip && !s.seen.getD x true then
        s := { s with seen := s.seen.setIfInBounds x true }
        touched := x :: touched
        if s.permanent.getD x false then units := (s.reason.getD x 0 - 1) :: units
    todo := #[]
    if i < s.trail.size - s.level0 then
      let x := s.trail.getD (s.trail.size - 1 - i) 0 / 2
      let r := s.reason.getD x 0
      if s.seen.getD x false && r != 0 then
        hints := (r - 1) :: hints
        todo := s.clauses.getD (r - 1) #[]
  for x in touched do s := { s with seen := s.seen.setIfInBounds x false }
  return (s, units ++ hints)

def emit (s : State) (c : Clause) (hints : List Nat) (rat : List (Nat × List Nat) := []) :
    State :=
  { s with
    out := s.out.push (.add c hints rat)
    clauses := s.clauses.push c.toArray
    done := s.done || c.isEmpty }

/-- Propagate permanently.  Every new permanent literal becomes an explicit unit clause. -/
def settle (s : State) : State := Id.run do
  let mut s := s.propagate
  for i in [s.level0:s.trail.size] do
    let l := s.trail.getD i 0
    let r := s.reason.getD (l / 2) 0 - 1
    s := { s with level0 := i }
    let cl := s.clauses.getD r #[]
    if cl.size != 1 then
      let hints := cl.toList.filterMap fun m =>
        if m == l then none else some (s.reason.getD (m / 2) 0 - 1)
      let n := s.clauses.size
      s := s.emit [l] (hints ++ [r])
      s := { s with reason := s.reason.setIfInBounds (l / 2) (n + 1) }
    s := { s with permanent := s.permanent.setIfInBounds (l / 2) true }
  s := { s with level0 := s.trail.size }
  if let some c := s.conflict then
    let hints := (s.clauses.getD c #[]).toList.map fun m => s.reason.getD (m / 2) 0 - 1
    s := s.emit [] (hints ++ [c])
  return s

/-- Undo the assignments after the first `n`, all of which have been propagated. -/
def undo (s : State) (n : Nat) : State := Id.run do
  let mut s := s
  for i in [n:s.trail.size] do
    let l := s.trail.getD i 0
    s := { s with
      value := s.value.setIfInBounds l 0
      reason := s.reason.setIfInBounds (l / 2) 0 }
  return { s with trail := s.trail.shrink n, qhead := n, conflict := none }

/-- Watch clause `n`, already stored in `clauses`. -/
def attach (s : State) (n : Nat) (key : List Nat) : State :=
  let (falses, rest) := key.partition s.isFalse
  let s := { s with
    clauses := s.clauses.setIfInBounds n (rest ++ falses).toArray
    index := s.index.insert key (n :: s.index.getD key []) }
  match rest with
  | [] => { s with conflict := s.conflict <|> some n }
  | [l] => if s.isTrue l then s else s.assign l (n + 1)
  | l :: m :: _ =>
    { s with watch := (s.watch.modify l (·.push n)).modify m (·.push n) }

/-- Canonical form of a clause: sorted, without duplicates. -/
def key (c : Clause) : List Nat :=
  let a := c.toArray.qsort (· < ·)
  a.foldr (fun l acc => if acc.head? == some l then acc else l :: acc) []

/-- Hints for the clauses containing `np`, the complement of the pivot of a RAT lemma.  Stops at
the first clause that is not refuted. -/
def ratHints (s : State) (np : Nat) : State × List (Nat × List Nat) := Id.run do
  let mut s := s
  let n := s.trail.size
  let mut out : Array (Nat × List Nat) := #[]
  for i in [0:s.clauses.size] do
    let d := s.clauses.getD i #[]
    if d.contains np then
      match d.find? fun l => l != np && s.isTrue l with
      | some l =>
        -- the reason of `l` is conflicting once `l` is assumed false
        let r := s.reason.getD (l / 2) 0
        if r != 0 then
          let (s', h) := s.explain (r - 1) l
          out := out.push (i, h)
          s := s'
      | none =>
        for l in d do
          if l != np && !s.isFalse l then s := s.assign (neg l) 0
        s := s.propagate
        let some k := s.conflict | return (s, [])
        let (s', h) := s.explain k (2 * s.value.size)
        out := out.push (i, h)
        s := s'.undo n
  return (s, out.toList)

/-- Find hints for the lemma `c` and add it. -/
def lemma_ (s : State) (c : Clause) : State := Id.run do
  let mut s := s
  let mut hints : Option (List Nat) := none
  let mut rat : List (Nat × List Nat) := []
  for l in c do
    if s.isTrue l then
      -- a permanent unit satisfies the lemma; tautologies get no hints and are rejected
      let r := s.reason.getD (l / 2) 0
      hints := some (if r = 0 then [] else [r - 1])
    else if !s.isFalse l then s := s.assign (neg l) 0
  if hints.isNone then
    s := s.propagate
    if let some d := s.conflict then
      -- a unit clause never watches anything, so the conflict clause has at least two literals
      let (s', h) := s.explain d (2 * s.value.size)
      s := s'
      hints := some h
    else if let p :: _ := c then
      (s, rat) := s.ratHints (neg p)
  s := s.undo s.level0
  let n := s.clauses.size
  s := s.emit c (hints.getD []) rat
  if s.done then return s
  return (s.attach n (key c)).settle

def delete (s : State) (c : Clause) : State :=
  let k := key c
  match s.index.getD k [] with
  | n :: ns =>
    -- unit clauses justify permanent literals and are kept
    if k.length < 2 then s else
    { s with
      index := s.index.insert k ns
      clauses := s.clauses.setIfInBounds n #[]
      out := s.out.push (.del [n]) }
  | [] => s

end State

end Elab

/-- Untrusted hint search for a DRAT proof. -/
def elaborate (f : Cnf) (proof : List DratStep) : List LratStep := Id.run do
  let added := proof.map fun | .add c => c | .del c => c
  let bound := (max (litBound f) (litBound added) + 1) / 2 + 1
  let mut s : Elab.State := {
    clauses := (f.map fun _ => #[]).toArray
    watch := Array.replicate (2 * bound) #[]
    value := Array.replicate (2 * bound) 0
    reason := Array.replicate bound 0
    permanent := Array.replicate bound false
    seen := Array.replicate bound false }
  let mut n := 0
  for c in f do
    s := s.attach n (Elab.State.key c)
    n := n + 1
  s := s.settle
  for p in proof do
    if s.done then break
    match p with
    | .add c => s := s.lemma_ c
    | .del c => s := s.delete c
  return s.out.toList

/-- **Refutation checker** for LRAT and DRAT proofs. -/
def checkUnsat (f : Cnf) : UnsatProof → Bool
  | .lrat ps => checkLrat f ps
  | .drat ps => checkLrat f (elaborate f ps)
  | .file text b => Stream.checkFile f text b

/-- An accepted proof shows that `f` is unsatisfiable. -/
theorem checkUnsat_sound {f : Cnf} {p : UnsatProof} (h : checkUnsat f p = true) : Unsat f := by
  cases p
  · exact checkLrat_sound h
  · exact checkLrat_sound h
  · exact Stream.checkFile_sound h

end VmcCheck
