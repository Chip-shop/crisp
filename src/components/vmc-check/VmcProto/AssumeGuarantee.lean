import VmcProto.CoreSV

/-!
# Hierarchical Assume-Guarantee & McMillan Circular Induction Soundness

Formalizes and proves soundness of:
1. **Hierarchical Assume-Guarantee / `veval` Local Proof Lifting**:
   - `ReachUnder`: reachability constrained by interface assumptions.
   - `SimulatesUnder`: projection `π : top.State → sub.State` simulating `top` in `sub` under
     an upstream/top-level assumption `A_top`.
   - `hierarchical_ag_lifting_sound` and `veval_local_proof_lifting_sound`: discharging `A_top`
     on `top` and verifying `A_sub → P_local` on `sub` proves `P_top` on `top`.
2. **McMillan-Style Time-Step Induction for Circular Assume-Guarantee**:
   - `HoldsBefore`: predicate holds strictly before step `k` (`t < k`) along a `k`-step trace.
   - `mcmillan_circular_ag_sound`: if `M1` assumes `A₂` at `t < k` to guarantee `A₁` at `k`,
     and symmetrically `M2` assumes `A₁` at `t < k` to guarantee `A₂` at `k`, then both
     `A₁` and `A₂` hold on all reachable states.
   - `mcmillan_two_module_sound`: compositional two-submodule version with projections `π₁, π₂`.
   - `mcmillan_n_module_circular_ag_sound`: generalization to an arbitrary indexed family of modules.
-/

namespace VmcProto
namespace TransSys

/-! ## Part 1: Hierarchical Assume-Guarantee & `veval` Local Proof Lifting -/

/-- Reachability restricted to executions where assumption `A` holds at every visited state. -/
inductive ReachUnder (sys : TransSys) (A : sys.State → Prop) : sys.State → Prop where
  | init {s : sys.State} : sys.Init s → A s → ReachUnder sys A s
  | step {s s' : sys.State} :
      ReachUnder sys A s → sys.Trans s s' → A s' → ReachUnder sys A s'

/-- Every state reachable under assumption `A` is unconditionally reachable. -/
theorem ReachUnder.toReach {sys : TransSys} {A : sys.State → Prop} {s : sys.State}
    (h : sys.ReachUnder A s) : sys.Reach s := by
  induction h with
  | init hi _ => exact Reach.init hi
  | step _ htr _ ih => exact Reach.step ih htr

/-- Every state reachable under assumption `A` satisfies `A`. -/
theorem ReachUnder.holds {sys : TransSys} {A : sys.State → Prop} {s : sys.State}
    (h : sys.ReachUnder A s) : A s := by
  cases h with
  | init _ ha => exact ha
  | step _ _ ha => exact ha

/-- Projection `π` simulates `top` in `sub` under interface assumption `A`. -/
structure SimulatesUnder (top sub : TransSys) (π : top.State → sub.State)
    (A : top.State → Prop) : Prop where
  /-- Initial states satisfying `A` project to initial states of `sub`. -/
  init_sim : ∀ s, top.Init s → A s → sub.Init (π s)
  /-- Transitions between states satisfying `A` project to transitions of `sub`. -/
  step_sim : ∀ s s', top.Trans s s' → A s → A s' → sub.Trans (π s) (π s')

/-- Under discharged assumption `A_top`, `SimulatesUnder` maps every reachable state of `top`
to a state of `sub` reachable under `A_sub`. -/
theorem simulatesUnder_preserves_reachUnder {top sub : TransSys}
    {π : top.State → sub.State} {A_top : top.State → Prop} {A_sub : sub.State → Prop}
    (hsim : SimulatesUnder top sub π A_top)
    (hcompat : ∀ s, A_top s → A_sub (π s))
    (hdischarge : ∀ s, top.Reach s → A_top s) :
    ∀ s, top.Reach s → sub.ReachUnder A_sub (π s) := by
  intro s hreach
  induction hreach with
  | @init s₀ hi =>
    have ha : A_top s₀ := hdischarge s₀ (Reach.init hi)
    exact ReachUnder.init (hsim.init_sim s₀ hi ha) (hcompat s₀ ha)
  | @step s₁ s₂ hr₁ htr ih =>
    have ha₁ : A_top s₁ := hdischarge s₁ hr₁
    have ha₂ : A_top s₂ := hdischarge s₂ (Reach.step hr₁ htr)
    exact ReachUnder.step ih (hsim.step_sim s₁ s₂ htr ha₁ ha₂) (hcompat s₂ ha₂)

/-- **Hierarchical Assume-Guarantee Soundness (constrained reachability form)**:
if `π` simulates `top` in `sub` under `A_top`, `A_top` is discharged on `top`, `A_top` implies
submodule assumption `A_sub ∘ π`, `sub` satisfies `P_local` on all states reachable under `A_sub`,
and `P_local ∘ π` implies `P_top`, then `top` satisfies `P_top` on all reachable states. -/
theorem hierarchical_ag_lifting_sound {top sub : TransSys}
    {π : top.State → sub.State}
    {A_top : top.State → Prop} {A_sub : sub.State → Prop}
    {P_local : sub.State → Prop} {P_top : top.State → Prop}
    (hsim : SimulatesUnder top sub π A_top)
    (hcompat : ∀ s, A_top s → A_sub (π s))
    (hdischarge : ∀ s, top.Reach s → A_top s)
    (hlocal : ∀ u, sub.ReachUnder A_sub u → P_local u)
    (hlift : ∀ s, P_local (π s) → P_top s) :
    ∀ s, top.Reach s → P_top s := by
  intro s hreach
  exact hlift s (hlocal (π s) (simulatesUnder_preserves_reachUnder hsim hcompat hdischarge s hreach))

/-- **`veval` Local Proof Lifting Soundness (`A → P_local` form)**:
if `π` simulates `top` in `sub` under interface assumption `A`, `A` is discharged on `top`,
the submodule satisfies `∀ u, sub.Reach u → A_local u → P_local u` (with `A s → A_local (π s)`),
and `P_local (π s) → top.Property s`, then `top` satisfies `∀ s, top.Reach s → top.Property s`. -/
theorem veval_local_proof_lifting_sound {top sub : TransSys}
    {π : top.State → sub.State}
    {A : top.State → Prop} {A_local : sub.State → Prop} {P_local : sub.State → Prop}
    (hsim : SimulatesUnder top sub π A)
    (hcompat : ∀ s, A s → A_local (π s))
    (hdischarge : ∀ s, top.Reach s → A s)
    (hsub : ∀ u, sub.Reach u → A_local u → P_local u)
    (hlift : ∀ s, P_local (π s) → top.Property s) :
    ∀ s, top.Reach s → top.Property s :=
  hierarchical_ag_lifting_sound hsim hcompat hdischarge
    (fun u hu => hsub u hu.toReach hu.holds)
    hlift

/-- Trace projection under `SimulatesUnder`: if `A` holds at every state of a `top` trace `tr`,
then `π ∘ tr.states` is a valid `sub` trace. -/
def traceProjectUnder {top sub : TransSys} {π : top.State → sub.State}
    {A : top.State → Prop} {k : Nat}
    (hsim : SimulatesUnder top sub π A)
    (tr : top.Trace k)
    (hA : ∀ i : Fin (k + 1), A (tr.states i)) :
    sub.Trace k where
  states i := π (tr.states i)
  init_ok := hsim.init_sim _ tr.init_ok (hA ⟨0, Nat.zero_lt_succ k⟩)
  step_ok i := hsim.step_sim _ _ (tr.step_ok i) (hA i.castSucc) (hA i.succ)

/-! ## Part 2: McMillan-Style Time-Step Induction for Circular Assume-Guarantee -/

/-- `P` holds at every strictly earlier time step `t < k` along a `k`-step trace `tr`.
When `k = 0`, `Fin 0` is empty so `HoldsBefore` holds vacuously (the base case at `t = 0`). -/
def HoldsBefore {sys : TransSys} {k : Nat} (tr : sys.Trace k) (P : sys.State → Prop) : Prop :=
  ∀ i : Fin k, P (tr.states i.castSucc)

/-- Core time-step induction lemma for McMillan circular assume-guarantee on traces. -/
theorem mcmillan_circular_ag_trace {sys : TransSys} {A₁ A₂ : sys.State → Prop}
    (hM1 : ∀ k (tr : sys.Trace k), HoldsBefore tr A₂ → A₁ tr.last)
    (hM2 : ∀ k (tr : sys.Trace k), HoldsBefore tr A₁ → A₂ tr.last) :
    ∀ k (tr : sys.Trace k), A₁ tr.last ∧ A₂ tr.last := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro tr
    have hprev : ∀ i : Fin k, A₁ (tr.states i.castSucc) ∧ A₂ (tr.states i.castSucc) := by
      intro i
      let tr' : sys.Trace i.val := tr.take i.val (Nat.le_of_lt i.isLt)
      have hres := ih i.val i.isLt tr'
      have hlast : tr'.last = tr.states i.castSucc := by
        simp only [tr', Trace.take_last]
        congr 1
      rw [hlast] at hres
      exact hres
    have hbefore₁ : HoldsBefore tr A₁ := fun i => (hprev i).1
    have hbefore₂ : HoldsBefore tr A₂ := fun i => (hprev i).2
    exact ⟨hM1 k tr hbefore₂, hM2 k tr hbefore₁⟩

/-- **McMillan Circular Assume-Guarantee Soundness**:
if `M1` assumes `A₂` at all `t < k` to guarantee `A₁` at `t = k`, and symmetrically `M2`
assumes `A₁` at all `t < k` to guarantee `A₂` at `t = k`, then both `A₁` and `A₂` hold on
all reachable states of `sys`. -/
theorem mcmillan_circular_ag_sound {sys : TransSys} {A₁ A₂ : sys.State → Prop}
    (hM1 : ∀ k (tr : sys.Trace k), HoldsBefore tr A₂ → A₁ tr.last)
    (hM2 : ∀ k (tr : sys.Trace k), HoldsBefore tr A₁ → A₂ tr.last) :
    (∀ s, sys.Reach s → A₁ s) ∧ (∀ s, sys.Reach s → A₂ s) := by
  have htrace := mcmillan_circular_ag_trace hM1 hM2
  constructor
  · intro s hreach
    rcases reach_iff_exists_trace.mp hreach with ⟨k, tr, rfl⟩
    exact (htrace k tr).1
  · intro s hreach
    rcases reach_iff_exists_trace.mp hreach with ⟨k, tr, rfl⟩
    exact (htrace k tr).2

/-- Causal simulation under source-state assumption `A`:
to simulate a transition `s → s'` in `sub`, `A` is only required at the pre-state `s`
(corresponding to registered/non-combinational-loop interface dependencies at `t < k`). -/
structure SimulatesOnSource (top sub : TransSys) (π : top.State → sub.State)
    (A : top.State → Prop) : Prop where
  /-- Initial states of `top` project unconditionally to initial states of `sub`. -/
  init_sim : ∀ s, top.Init s → sub.Init (π s)
  /-- Transitions from a state satisfying `A` project to transitions of `sub`. -/
  step_sim : ∀ s s', top.Trans s s' → A s → sub.Trans (π s) (π s')

/-- Project a `k`-step `top` trace to `sub` using `SimulatesOnSource` when `A` holds at `t < k`. -/
def traceProjectOnSource {top sub : TransSys} {π : top.State → sub.State}
    {A : top.State → Prop} {k : Nat}
    (hsim : SimulatesOnSource top sub π A)
    (tr : top.Trace k)
    (hbefore : HoldsBefore tr A) :
    sub.Trace k where
  states i := π (tr.states i)
  init_ok := hsim.init_sim _ tr.init_ok
  step_ok i := hsim.step_sim _ _ (tr.step_ok i) (hbefore i)

@[simp]
theorem traceProjectOnSource_states {top sub : TransSys} {π : top.State → sub.State}
    {A : top.State → Prop} {k : Nat}
    (hsim : SimulatesOnSource top sub π A) (tr : top.Trace k) (hbefore : HoldsBefore tr A)
    (i : Fin (k + 1)) :
    (traceProjectOnSource hsim tr hbefore).states i = π (tr.states i) := rfl

@[simp]
theorem traceProjectOnSource_last {top sub : TransSys} {π : top.State → sub.State}
    {A : top.State → Prop} {k : Nat}
    (hsim : SimulatesOnSource top sub π A) (tr : top.Trace k) (hbefore : HoldsBefore tr A) :
    (traceProjectOnSource hsim tr hbefore).last = π tr.last := rfl

/-- **Compositional Two-Module McMillan Circular Assume-Guarantee Soundness**:
given a top-level system `top` and two submodules `M1`, `M2` with projections `π₁, π₂`:
- `M1` simulates `top` assuming `G₂ ∘ π₂` at pre-states and locally proves
  `HoldsBefore A₂_in → G₁` at `k`;
- `M2` simulates `top` assuming `G₁ ∘ π₁` at pre-states and locally proves
  `HoldsBefore A₁_in → G₂` at `k`;
- interface wiring connects `G₂ ∘ π₂ → A₂_in ∘ π₁` and `G₁ ∘ π₁ → A₁_in ∘ π₂`.
Then both `G₁ ∘ π₁` and `G₂ ∘ π₂` hold on all reachable states of `top`. -/
theorem mcmillan_two_module_sound {top M1 M2 : TransSys}
    {π₁ : top.State → M1.State} {π₂ : top.State → M2.State}
    {G₁ : M1.State → Prop} {G₂ : M2.State → Prop}
    {A₂_in : M1.State → Prop} {A₁_in : M2.State → Prop}
    (hsim₁ : SimulatesOnSource top M1 π₁ (fun s => G₂ (π₂ s)))
    (hsim₂ : SimulatesOnSource top M2 π₂ (fun s => G₁ (π₁ s)))
    (hwire₁ : ∀ s, G₂ (π₂ s) → A₂_in (π₁ s))
    (hwire₂ : ∀ s, G₁ (π₁ s) → A₁_in (π₂ s))
    (hM1 : ∀ k (tr₁ : M1.Trace k), HoldsBefore tr₁ A₂_in → G₁ tr₁.last)
    (hM2 : ∀ k (tr₂ : M2.Trace k), HoldsBefore tr₂ A₁_in → G₂ tr₂.last) :
    (∀ s, top.Reach s → G₁ (π₁ s)) ∧ (∀ s, top.Reach s → G₂ (π₂ s)) := by
  apply mcmillan_circular_ag_sound (A₁ := fun s => G₁ (π₁ s)) (A₂ := fun s => G₂ (π₂ s))
  · intro k tr hbefore₂
    let tr₁ := traceProjectOnSource hsim₁ tr hbefore₂
    have hbefore₁_in : HoldsBefore tr₁ A₂_in := fun i => hwire₁ _ (hbefore₂ i)
    simpa [tr₁] using hM1 k tr₁ hbefore₁_in
  · intro k tr hbefore₁
    let tr₂ := traceProjectOnSource hsim₂ tr hbefore₁
    have hbefore₂_in : HoldsBefore tr₂ A₁_in := fun i => hwire₂ _ (hbefore₁ i)
    simpa [tr₂] using hM2 k tr₂ hbefore₂_in

/-- **`N`-Module McMillan Circular Assume-Guarantee Soundness**:
generalization of time-step induction to an arbitrary indexed family of module guarantees
`A : ι → sys.State → Prop`. -/
theorem mcmillan_n_module_circular_ag_sound {ι : Type _} {sys : TransSys}
    {A : ι → sys.State → Prop}
    (hmod : ∀ j k (tr : sys.Trace k), (∀ i, HoldsBefore tr (A i)) → A j tr.last) :
    ∀ j s, sys.Reach s → A j s := by
  have htrace : ∀ k (tr : sys.Trace k), ∀ j, A j tr.last := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro tr j
      have hbefore : ∀ i, HoldsBefore tr (A i) := by
        intro i idx
        let tr' : sys.Trace idx.val := tr.take idx.val (Nat.le_of_lt idx.isLt)
        have hres := ih idx.val idx.isLt tr' i
        have hlast : tr'.last = tr.states idx.castSucc := by
          simp only [tr', Trace.take_last]
          congr 1
        rw [hlast] at hres
        exact hres
      exact hmod j k tr hbefore
  intro j s hreach
  rcases reach_iff_exists_trace.mp hreach with ⟨k, tr, rfl⟩
  exact htrace k tr j

end TransSys
end VmcProto
