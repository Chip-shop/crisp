import VmcCheck.Wf

/-!
# Verified counterexample checker

`checkAigerCex` replays a witness.  Each step is simulated by untrusted code and the resulting
valuation is then *checked* against the circuit equations, the current state, the witness inputs
and the constraints.
-/

namespace VmcCheck

open VmcProto

/-- A finite counterexample: the claimed bad-state properties (indices into `badLits`), the
initial latch values and one input vector per step. -/
structure Witness where
  props : List Nat := []
  init : Array Bool
  inputs : List (Array Bool)
deriving Repr, Inhabited, DecidableEq

/-- An array read as a valuation. -/
def arrVal (v : Array Bool) : Valuation := fun x => v.getD x false

namespace Aiger

/-- Untrusted simulation of one step. -/
def simulate (a : Aiger) (gates : List AndGate) (st i : Array Bool) : Array Bool :=
  let v := Array.replicate (a.maxVar + 1) false
  let v := (List.range a.numInputs).foldl
    (fun (v : Array Bool) j => v.setIfInBounds (a.inputVar j) (i.getD j false)) v
  let v := (List.range a.numLatches).foldl
    (fun (v : Array Bool) j => v.setIfInBounds (a.latchVar j) (st.getD j false)) v
  gates.foldl
    (fun (v : Array Bool) g =>
      let b := litVal (arrVal v) g.rhs0 && litVal (arrVal v) g.rhs1
      v.setIfInBounds g.var b) v

/-- `v` is a consistent valuation of state `st` and input `i` satisfying the constraints selected by
`now`. -/
def frameOk (a : Aiger) (now : Nat → Bool) (st i v : Array Bool) : Bool :=
  arrVal v 0 == false &&
  a.ands.all (fun g => arrVal v g.var == (litVal (arrVal v) g.rhs0 && litVal (arrVal v) g.rhs1)) &&
  (List.range a.numLatches).all (fun j => arrVal v (a.latchVar j) == st.getD j false) &&
  (List.range a.numInputs).all (fun j => arrVal v (a.inputVar j) == i.getD j false) &&
  a.constraints.all (fun l => !now l || litVal (arrVal v) l)

/-- Next state as an array. -/
def nextArr (a : Aiger) (v : Array Bool) : Array Bool :=
  a.latches.map fun l => litVal (arrVal v) l.next

/-- The state stored in an array. -/
def stateArr (a : Aiger) (st : Array Bool) : a.State := fun j => st.getD j false

/-- The witness's initial vector agrees with the reset values. -/
def initOk (a : Aiger) (st : Array Bool) : Bool :=
  (List.range a.numLatches).all fun j =>
    match a.latchInit j with
    | none => true
    | some b => st.getD j false == b

/-- Replay a witness from state `st`; the bad state must occur at the last input vector.  There only
the constraints selected by `now` are required. -/
def replay (a : Aiger) (now : Nat → Bool) (gates : List AndGate) (props : List Nat) :
    Array Bool → List (Array Bool) → Bool
  | _, [] => false
  | st, i :: is =>
    let v := a.simulate gates st i
    i.size == a.numInputs && a.frameOk (if is.isEmpty then now else sel false) st i v &&
    if is.isEmpty then
      a.badLits.any (litVal (arrVal v)) &&
      props.all (fun p => litVal (arrVal v) (a.badLits.getD p 0))
    else replay a now gates props (a.nextArr v) is

end Aiger

/-- Counterexample checker for the property under a selection of the constraints, see `sysIf`. -/
def checkAigerCexIf (now : Nat → Bool) (a : Aiger) (w : Witness) : Bool :=
  a.wf && w.init.size == a.numLatches && a.initOk w.init &&
    a.replay now (a.orderedGates a.topoOrder) w.props w.init w.inputs

/-- **Counterexample checker.** -/
def checkAigerCex : Aiger → Witness → Bool := checkAigerCexIf (Aiger.sel false)

theorem frameOk_spec {a : Aiger} {now : Nat → Bool} {st i v : Array Bool}
    (h : a.frameOk now st i v = true) :
    a.Consistent (arrVal v) ∧ a.stateOf (arrVal v) = a.stateArr st ∧
      a.inputOf (arrVal v) = (fun j => i.getD j.val false) ∧ a.NowHold now (arrVal v) := by
  simp only [Aiger.frameOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2⟩, funext fun j => h3 j j.isLt, funext fun j => h4 j j.isLt,
    fun l hl hn => by simpa [hn] using h5 l hl⟩

theorem nowHold_all {a : Aiger} {v : Valuation} :
    a.NowHold (Aiger.sel false) v ↔ a.ConstraintsHold v := by
  simp [Aiger.NowHold, Aiger.ConstraintsHold, Aiger.sel]

theorem nextArr_spec (a : Aiger) (v : Array Bool) :
    a.stateArr (a.nextArr v) = a.nextOf (arrVal v) := by
  funext j
  simp [Aiger.stateArr, Aiger.nextArr, Aiger.nextOf, Aiger.latchNext,
    Array.getD_eq_getD_getElem?]

theorem replay_sound {a : Aiger} {now : Nat → Bool} {gates : List AndGate} {props : List Nat} :
    ∀ {is : List (Array Bool)} {st : Array Bool}, a.replay now gates props st is = true →
      (a.sysIf now).Reach (a.stateArr st) →
        ∃ s, (a.sysIf now).Reach s ∧ ¬ (a.sysIf now).Property s
  | [], _, h, _ => by cases h
  | i :: is, st, h, hr => by
    simp only [Aiger.replay, Bool.and_eq_true] at h
    obtain ⟨⟨_, hf⟩, h⟩ := h
    obtain ⟨hc, hs, _, hk⟩ := frameOk_spec hf
    split at h
    · rename_i he
      simp only [he, ite_true] at hk
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      exact ⟨_, hr, fun hp => hp _ hc hs hk h.1⟩
    · rename_i he
      simp only [he] at hk
      refine replay_sound h (.step hr ⟨_, hc, hs, nowHold_all.mp hk, nextArr_spec a _⟩)

theorem checkAigerCexIf_sound {now : Nat → Bool} {a : Aiger} {w : Witness}
    (h : checkAigerCexIf now a w = true) : ¬ (a.sysIf now).Safe := by
  simp only [checkAigerCexIf, Bool.and_eq_true] at h
  obtain ⟨⟨_, hi⟩, h⟩ := h
  have hinit : (a.sysIf now).Init (a.stateArr w.init) := by
    intro j b hb
    have := List.all_eq_true.mp hi j (List.mem_range.mpr j.isLt)
    rw [hb] at this
    exact (beq_iff_eq.mp this : _)
  obtain ⟨s, hr, hp⟩ := replay_sound h (.init hinit)
  exact fun hsafe => hp (hsafe s hr)

/-- **Soundness of the counterexample checker**: an accepted witness refutes safety. -/
theorem checkAigerCex_sound {a : Aiger} {w : Witness} (h : checkAigerCex a w = true) :
    ¬ a.toTransSys.Safe := by
  have := checkAigerCexIf_sound h
  rwa [Aiger.sysIf_sel] at this

/-- The same result in the vocabulary of Wave 1: an accepted witness yields a BMC
counterexample. -/
theorem checkAigerCex_counterexample {a : Aiger} {w : Witness} (h : checkAigerCex a w = true) :
    ∃ k, Nonempty (a.toTransSys.Counterexample k) := by
  refine TransSys.exists_violation_iff_exists_cex.mp (Classical.byContradiction fun hc => ?_)
  exact checkAigerCex_sound h fun s hr =>
    Classical.byContradiction fun hp => hc ⟨s, hr, hp⟩

end VmcCheck
