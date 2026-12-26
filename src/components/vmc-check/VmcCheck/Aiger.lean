import VmcCheck.Lit
import VmcProto

/-!
# AIGER 1.9 circuits and their transition-system semantics

The semantics is relational: a valuation `v` of all circuit variables is *consistent* when
variable `0` is false and every AND gate equation holds.  It does not mention an evaluation
order, so it is a direct reading of the AIGER specification.  `VmcCheck.Wf` proves that for
every circuit accepted by the well-formedness check this relation is a function of the current
state and inputs.

Invariant constraints follow AIGER 1.9: a counterexample must satisfy every constraint in all
steps up to and including the step in which the bad literal is true.
-/

namespace VmcCheck

open VmcProto

/-- An AIGER latch.  `init = none` is an uninitialized latch (reset literal = own literal). -/
structure Latch where
  var : Nat
  next : Nat
  init : Option Bool
deriving Repr, Inhabited, DecidableEq

/-- An AND gate `var = rhs0 ∧ rhs1`; the right-hand sides are literals. -/
structure AndGate where
  var : Nat
  rhs0 : Nat
  rhs1 : Nat
deriving Repr, Inhabited, DecidableEq

/-- An AIGER 1.9 circuit.  Inputs, latches and gates are stored by variable, all other
fields by literal. -/
structure Aiger where
  maxVar : Nat
  inputs : Array Nat
  latches : Array Latch
  outputs : Array Nat
  ands : Array AndGate
  bads : Array Nat := #[]
  constraints : Array Nat := #[]
  justice : Array (Array Nat) := #[]
  fairness : Array Nat := #[]
deriving Repr, Inhabited, DecidableEq

namespace Aiger

/-- Number of latches. -/
abbrev numLatches (a : Aiger) : Nat := a.latches.size

/-- Number of primary inputs. -/
abbrev numInputs (a : Aiger) : Nat := a.inputs.size

/-- Variable of latch `j`. -/
def latchVar (a : Aiger) (j : Nat) : Nat := (a.latches.getD j default).var

/-- Next-state literal of latch `j`. -/
def latchNext (a : Aiger) (j : Nat) : Nat := (a.latches.getD j default).next

/-- Reset value of latch `j`. -/
def latchInit (a : Aiger) (j : Nat) : Option Bool := (a.latches.getD j default).init

/-- Variable of input `j`. -/
def inputVar (a : Aiger) (j : Nat) : Nat := a.inputs.getD j 0

/-- The bad-state literals.  Files that use none of the AIGER 1.9 sections follow the older
convention that outputs are bad-state detectors. -/
def badLits (a : Aiger) : List Nat :=
  if a.bads.isEmpty && a.constraints.isEmpty && a.justice.isEmpty && a.fairness.isEmpty then
    a.outputs.toList
  else a.bads.toList

/-- A register valuation. -/
abbrev State (a : Aiger) := Fin a.numLatches → Bool

/-- A primary-input valuation. -/
abbrev Input (a : Aiger) := Fin a.numInputs → Bool

/-- `v` satisfies the combinational equations of `a`. -/
def Consistent (a : Aiger) (v : Valuation) : Prop :=
  v 0 = false ∧ ∀ g ∈ a.ands, v g.var = (litVal v g.rhs0 && litVal v g.rhs1)

/-- The state part of a valuation. -/
def stateOf (a : Aiger) (v : Valuation) : a.State := fun j => v (a.latchVar j)

/-- The input part of a valuation. -/
def inputOf (a : Aiger) (v : Valuation) : a.Input := fun j => v (a.inputVar j)

/-- The next state computed by a valuation. -/
def nextOf (a : Aiger) (v : Valuation) : a.State := fun j => litVal v (a.latchNext j)

/-- All invariant constraints hold. -/
def ConstraintsHold (a : Aiger) (v : Valuation) : Prop := ∀ l ∈ a.constraints, litVal v l = true

/-- Some bad-state literal is true. -/
def BadHolds (a : Aiger) (v : Valuation) : Prop := ∃ l ∈ a.badLits, litVal v l = true

/-- Reset states: initialized latches have their reset value, the others are free. -/
def InitState (a : Aiger) (s : a.State) : Prop :=
  ∀ (j : Fin a.numLatches) (b : Bool), a.latchInit j = some b → s j = b

/-- One clock step from `s` to `s'` under some input satisfying the constraints. -/
def Step (a : Aiger) (s s' : a.State) : Prop :=
  ∃ v, a.Consistent v ∧ a.stateOf v = s ∧ a.ConstraintsHold v ∧ s' = a.nextOf v

/-- No input makes a bad literal true in state `s`.  Inputs violating a constraint are ignored,
unless `strict` is set. -/
def NoBad (a : Aiger) (strict : Bool) (s : a.State) : Prop :=
  ∀ v, a.Consistent v → a.stateOf v = s → (strict = false → a.ConstraintsHold v) → ¬ a.BadHolds v

/-- The Wave 1 transition system of a circuit, with a choice of property strength.
`strict = true` is used only for the guarantees of circular assume-guarantee reasoning. -/
def sys (a : Aiger) (strict : Bool) : TransSys where
  State := a.State
  Init := a.InitState
  Trans := a.Step
  Property := a.NoBad strict

/-- **AIGER 1.9 safety semantics** as a Wave 1 `TransSys`. -/
def toTransSys (a : Aiger) : TransSys := a.sys false

/-- The unconstrained-guarantee semantics: the bad literals must be false in every reachable
state for *every* input, even one violating a constraint in that same step. -/
def toStrictTransSys (a : Aiger) : TransSys := a.sys true

/-- The constraints selected by `now` hold. -/
def NowHold (a : Aiger) (now : Nat → Bool) (v : Valuation) : Prop :=
  ∀ l ∈ a.constraints, now l = true → litVal v l = true

/-- The property under a selection of the constraints: in the current step only the constraints with
`now l = true` are assumed, in all earlier steps every constraint is. -/
def NoBadIf (a : Aiger) (now : Nat → Bool) (s : a.State) : Prop :=
  ∀ v, a.Consistent v → a.stateOf v = s → a.NowHold now v → ¬ a.BadHolds v

/-- `sys` with an arbitrary selection of the constraints assumed in the current step. -/
def sysIf (a : Aiger) (now : Nat → Bool) : TransSys where
  State := a.State
  Init := a.InitState
  Trans := a.Step
  Property := a.NoBadIf now

/-- The selection used by `sys`: no constraint if `strict`, otherwise all of them. -/
def sel (strict : Bool) : Nat → Bool := fun _ => !strict

theorem sysIf_sel (a : Aiger) (strict : Bool) : a.sysIf (sel strict) = a.sys strict := by
  have : a.NoBadIf (sel strict) = a.NoBad strict := by
    funext s
    cases strict <;> simp [NoBadIf, NoBad, NowHold, ConstraintsHold, sel]
  simp only [sysIf, sys, this]

theorem safe_of_sel (a : Aiger) {strict : Bool} (h : (a.sysIf (sel strict)).Safe) :
    (a.sys strict).Safe := by
  rw [← sysIf_sel]; exact h

/-- The strict property is at least as strong as the AIGER property. -/
theorem safe_of_strict {a : Aiger} (h : a.toStrictTransSys.Safe) : a.toTransSys.Safe := by
  have hr : ∀ s, a.toTransSys.Reach s → a.toStrictTransSys.Reach s := by
    intro s hs
    induction hs with
    | init hi => exact .init hi
    | step _ ht ih => exact .step ih ht
  exact fun s hs v hv hst _ => h s (hr s hs) v hv hst (fun hf => by cases hf)

end Aiger
end VmcCheck
