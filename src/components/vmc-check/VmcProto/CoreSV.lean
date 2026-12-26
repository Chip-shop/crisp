/-!
# CoreSV / Synchronous Hardware Transition Systems

Foundational transition-system semantics for synchronous hardware model checking.
This module defines:
- `TransSys`: relational synchronous transition system (`State`, `Init`, `Trans`, `Property`).
- `CoreSVModule`: functional clocked RTL module with explicit inputs, lowering to `TransSys`
  (and aligning directly with `Cslib.LTS State Input` via `UnlabelledTr`).
- `Reach` and `ReachN`: inductive and step-indexed reachability.
- `Path` and `Trace`: uninitialized and initialized `k`-step execution paths, with prefix
  (`take`), extension (`snoc`), and suffix (`suffixPath`) combinators.
-/

namespace VmcProto

/-- A relational synchronous hardware transition system with a safety property. -/
structure TransSys.{u} where
  /-- State space (e.g., register valuation). -/
  State : Type u
  /-- Initial-state predicate (reset states). -/
  Init : State → Prop
  /-- Single-cycle synchronous transition relation. -/
  Trans : State → State → Prop
  /-- Safety property expected to hold on all reachable states. -/
  Property : State → Prop

/-- A deterministic clocked Core-SV hardware module with primary inputs. -/
structure CoreSVModule.{u, v} where
  /-- State register type. -/
  State : Type u
  /-- Primary input port type. -/
  Input : Type v
  /-- Initial state constraint. -/
  init : State → Prop
  /-- Combinational next-state function. -/
  next : State → Input → State
  /-- State safety assertion. -/
  prop : State → Prop

namespace CoreSVModule

/-- Labelled transition relation matching `Cslib.LTS State Input`. -/
def labeledTrans (m : CoreSVModule) (s : m.State) (inp : m.Input) (s' : m.State) : Prop :=
  m.next s inp = s'

/-- Lower a clocked Core-SV module to a `TransSys` by existentially quantifying inputs
(corresponding to `Cslib.LTS.UnlabelledTr`). -/
def toTransSys (m : CoreSVModule) : TransSys where
  State := m.State
  Init := m.init
  Trans s s' := ∃ inp : m.Input, m.labeledTrans s inp s'
  Property := m.prop

end CoreSVModule

namespace TransSys

/-- Inductive reachability: states reachable from `Init` in zero or more `Trans` steps. -/
inductive Reach (sys : TransSys) : sys.State → Prop where
  | init {s : sys.State} : sys.Init s → Reach sys s
  | step {s s' : sys.State} : Reach sys s → sys.Trans s s' → Reach sys s'

/-- Step-indexed reachability: states reachable from `Init` in exactly `n` steps. -/
inductive ReachN (sys : TransSys) : Nat → sys.State → Prop where
  | zero {s : sys.State} : sys.Init s → ReachN sys 0 s
  | succ {n : Nat} {s s' : sys.State} :
      ReachN sys n s → sys.Trans s s' → ReachN sys (n + 1) s'

/-- `P` holds on every reachable state of `sys`. -/
def Always (sys : TransSys) (P : sys.State → Prop) : Prop :=
  ∀ s, sys.Reach s → P s

/-- Global safety of `sys`: `Property` holds on every reachable state. -/
def Safe (sys : TransSys) : Prop :=
  sys.Always sys.Property

/-- An uninitialized `k`-step transition path (visiting `k + 1` states). -/
structure Path (sys : TransSys) (k : Nat) where
  /-- Sequence of `k + 1` states indexed by `Fin (k + 1)`. -/
  states : Fin (k + 1) → sys.State
  /-- Every adjacent pair satisfies `sys.Trans`. -/
  step_ok : ∀ i : Fin k, sys.Trans (states i.castSucc) (states i.succ)

namespace Path

/-- First state of a path (index `0`). -/
def first {sys : TransSys} {k : Nat} (p : sys.Path k) : sys.State :=
  p.states ⟨0, Nat.zero_lt_succ k⟩

/-- Final state of a path (index `k`). -/
def last {sys : TransSys} {k : Nat} (p : sys.Path k) : sys.State :=
  p.states (Fin.last k)

/-- Drop the first state of a `(k + 1)`-step path to obtain a `k`-step path. -/
def tail {sys : TransSys} {k : Nat} (p : sys.Path (k + 1)) : sys.Path k where
  states i := p.states i.succ
  step_ok i := p.step_ok i.succ

@[simp]
theorem tail_last {sys : TransSys} {k : Nat} (p : sys.Path (k + 1)) :
    p.tail.last = p.last := rfl

end Path

/-- An initialized `k`-step execution trace starting in `Init`. -/
structure Trace (sys : TransSys) (k : Nat) extends sys.Path k where
  /-- The starting state satisfies `sys.Init`. -/
  init_ok : sys.Init (states ⟨0, Nat.zero_lt_succ k⟩)

namespace Trace

/-- Zero-step trace consisting of a single initial state. -/
def single {sys : TransSys} {s : sys.State} (hs : sys.Init s) : sys.Trace 0 where
  states _ := s
  step_ok i := Fin.elim0 i
  init_ok := hs

@[simp]
theorem single_last {sys : TransSys} {s : sys.State} (hs : sys.Init s) :
    (Trace.single hs).last = s := rfl

/-- Append one valid transition to the end of a `k`-step trace. -/
def snoc {sys : TransSys} {k : Nat} (tr : sys.Trace k) {s' : sys.State}
    (hstep : sys.Trans tr.last s') : sys.Trace (k + 1) where
  states i :=
    if hi : i.val < k + 1 then
      tr.states ⟨i.val, hi⟩
    else
      s'
  init_ok := by
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    exact tr.init_ok
  step_ok i := by
    by_cases hi : i.val < k
    · have h1 : i.val < k + 1 := Nat.lt_succ_of_lt hi
      have h2 : i.val + 1 < k + 1 := Nat.succ_lt_succ hi
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      exact tr.step_ok ⟨i.val, hi⟩
    · have heq : i.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi)
      have h1 : i.val < k + 1 := i.isLt
      have h2 : ¬ (i.val + 1 < k + 1) := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      have hfin : (⟨i.val, h1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
      rw [hfin]
      exact hstep

@[simp]
theorem snoc_last {sys : TransSys} {k : Nat} (tr : sys.Trace k) {s' : sys.State}
    (hstep : sys.Trans tr.last s') : (tr.snoc hstep).last = s' := by
  simp only [Path.last, snoc, Fin.last]
  have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
  simp [hnot]

/-- Prefix of a `k`-step trace of length `m ≤ k`. -/
def take {sys : TransSys} {k : Nat} (tr : sys.Trace k) (m : Nat) (hm : m ≤ k) :
    sys.Trace m where
  states i := tr.states ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩
  step_ok i := tr.step_ok ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  init_ok := tr.init_ok

@[simp]
theorem take_last {sys : TransSys} {k : Nat} (tr : sys.Trace k) (m : Nat) (hm : m ≤ k) :
    (tr.take m hm).last = tr.states ⟨m, Nat.lt_succ_of_le hm⟩ := rfl

/-- Extract the trailing `k`-step path from an `n`-step trace (`k ≤ n`). -/
def suffixPath {sys : TransSys} {n : Nat} (tr : sys.Trace n) (k : Nat) (hk : k ≤ n) :
    sys.Path k where
  states j := tr.states ⟨n - k + j.val, by omega⟩
  step_ok j := by
    have hidx : n - k + j.val < n := by omega
    have hstep := tr.step_ok ⟨n - k + j.val, hidx⟩
    have h1 : (⟨n - k + j.val, hidx⟩ : Fin n).castSucc = ⟨n - k + j.castSucc.val, by omega⟩ := by
      apply Fin.ext; rfl
    have h2 : (⟨n - k + j.val, hidx⟩ : Fin n).succ = ⟨n - k + j.succ.val, by omega⟩ := by
      apply Fin.ext; simp [Fin.succ]; omega
    rw [h1, h2] at hstep
    exact hstep

@[simp]
theorem suffixPath_last {sys : TransSys} {n : Nat} (tr : sys.Trace n) (k : Nat) (hk : k ≤ n) :
    (tr.suffixPath k hk).last = tr.last := by
  simp only [Path.last, suffixPath, Fin.last]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Every state at index `i` of a trace is reachable in `i.val` steps. -/
theorem reachN_at {sys : TransSys} {k : Nat} (tr : sys.Trace k) :
    ∀ (i : Fin (k + 1)), sys.ReachN i.val (tr.states i) := by
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    exact ReachN.zero tr.init_ok
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_succ_of_lt hm_lt)
    have hstep := tr.step_ok ⟨m, hm_lt⟩
    exact ReachN.succ hprev hstep

/-- Every `ReachN` state is `Reach`. -/
theorem _root_.VmcProto.TransSys.ReachN.toReach {sys : TransSys} {n : Nat} {s : sys.State}
    (h : sys.ReachN n s) : sys.Reach s := by
  induction h with
  | zero hi => exact Reach.init hi
  | succ _ hstep ih => exact Reach.step ih hstep

/-- Every state visited by a trace is reachable. -/
theorem reach_at {sys : TransSys} {k : Nat} (tr : sys.Trace k) (i : Fin (k + 1)) :
    sys.Reach (tr.states i) :=
  (tr.reachN_at i).toReach

/-- The final state of a trace is reachable. -/
theorem reach_last {sys : TransSys} {k : Nat} (tr : sys.Trace k) :
    sys.Reach tr.last :=
  tr.reach_at (Fin.last k)

end Trace

/-- Every `Reach` state is reachable in some finite number of steps `n`. -/
theorem Reach.exists_reachN {sys : TransSys} {s : sys.State} (h : sys.Reach s) :
    ∃ n, sys.ReachN n s := by
  induction h with
  | init hi => exact ⟨0, ReachN.zero hi⟩
  | step _ hstep ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, ReachN.succ hn hstep⟩

/-- Reachability is equivalent to step-indexed reachability for some `n`. -/
theorem reach_iff_exists_reachN {sys : TransSys} {s : sys.State} :
    sys.Reach s ↔ ∃ n, sys.ReachN n s :=
  ⟨Reach.exists_reachN, fun ⟨_, hn⟩ => hn.toReach⟩

/-- Every `n`-step reachable state is the final state of an `n`-step trace. -/
theorem ReachN.exists_trace {sys : TransSys} {n : Nat} {s : sys.State}
    (h : sys.ReachN n s) : ∃ tr : sys.Trace n, tr.last = s := by
  induction h with
  | zero hi =>
    exact ⟨Trace.single hi, rfl⟩
  | succ _ hstep ih =>
    rcases ih with ⟨tr, hlast⟩
    rw [← hlast] at hstep
    exact ⟨tr.snoc hstep, Trace.snoc_last tr hstep⟩

/-- Reachability is equivalent to being the final state of some finite trace. -/
theorem reach_iff_exists_trace {sys : TransSys} {s : sys.State} :
    sys.Reach s ↔ ∃ k, ∃ tr : sys.Trace k, tr.last = s := by
  constructor
  · intro h
    rcases h.exists_reachN with ⟨k, hk⟩
    rcases hk.exists_trace with ⟨tr, hlast⟩
    exact ⟨k, tr, hlast⟩
  · rintro ⟨_, tr, rfl⟩
    exact tr.reach_last

end TransSys
end VmcProto
