import VmcProto.CoreSV

/-!
# Inductive Invariant & `k`-Induction Soundness

Formalizes and proves soundness of:
1. Standard inductive invariants (`IsInductiveInv`, `inductive_invariant_sound`).
2. General `k`-induction (`KBase`, `KStep`, `k_induction_sound`) for any `k : Nat`,
   including trace-based base formulation (`KBaseTrace`, `k_induction_trace_sound`)
   and strengthened `k`-induction with an auxiliary invariant `I` (`k_induction_with_inv_sound`).
-/

namespace VmcProto
namespace TransSys

/-- `I` is an inductive invariant of `sys`: closed under `Init` and `Trans`. -/
structure IsInductiveInv (sys : TransSys) (I : sys.State → Prop) : Prop where
  /-- Initiation: all initial states satisfy `I`. -/
  init : ∀ s, sys.Init s → I s
  /-- Consecution: `I` is preserved by every transition. -/
  step : ∀ s s', I s → sys.Trans s s' → I s'

/-- Every reachable state satisfies any inductive invariant `I`. -/
theorem inductive_invariant_always {sys : TransSys} {I : sys.State → Prop}
    (hinv : sys.IsInductiveInv I) :
    ∀ s, sys.Reach s → I s := by
  intro s hreach
  induction hreach with
  | init hi => exact hinv.init _ hi
  | step _ htr ih => exact hinv.step _ _ ih htr

/-- **Inductive Invariant Soundness**:
if `I` is an inductive invariant and implies `sys.Property`, then every reachable state
satisfies `sys.Property`. -/
theorem inductive_invariant_sound {sys : TransSys} {I : sys.State → Prop}
    (hinv : sys.IsInductiveInv I)
    (hsafe : ∀ s, I s → sys.Property s) :
    ∀ s, sys.Reach s → sys.Property s :=
  fun s hreach => hsafe s (inductive_invariant_always hinv s hreach)

/-- `k`-step base case (step-indexed): every state reachable in fewer than `k` steps satisfies `P`.
For `k = 1`, this requires `Init s → P s`. -/
def KBase (sys : TransSys) (P : sys.State → Prop) (k : Nat) : Prop :=
  ∀ m, m < k → ∀ s, sys.ReachN m s → P s

/-- `k`-step base case (trace-based): every valid `m`-step trace with `m < k` ends in `P`. -/
def KBaseTrace (sys : TransSys) (P : sys.State → Prop) (k : Nat) : Prop :=
  ∀ m, m < k → ∀ tr : sys.Trace m, P tr.last

/-- `k`-step inductive step: on every uninitialized `k`-step path `s_0 → ... → s_k`,
if the first `k` states `s_0, ..., s_{k-1}` satisfy `P`, then `s_k` satisfies `P`.
For `k = 1`, this is `∀ s_0 s_1, Trans s_0 s_1 → P s_0 → P s_1`. -/
def KStep (sys : TransSys) (P : sys.State → Prop) (k : Nat) : Prop :=
  ∀ p : sys.Path k, (∀ i : Fin k, P (p.states i.castSucc)) → P p.last

/-- `KBase` and `KBaseTrace` are equivalent. -/
theorem kBase_iff_kBaseTrace {sys : TransSys} {P : sys.State → Prop} {k : Nat} :
    sys.KBase P k ↔ sys.KBaseTrace P k := by
  constructor
  · intro hbase m hm tr
    exact hbase m hm tr.last (tr.reachN_at (Fin.last m))
  · intro hbase m hm s hreach
    rcases hreach.exists_trace with ⟨tr, rfl⟩
    exact hbase m hm tr

/-- Core strong-induction lemma: `KBase P k` and `KStep P k` imply `P` at every depth `n`. -/
theorem k_induction_reachN {sys : TransSys} {P : sys.State → Prop} {k : Nat}
    (hbase : sys.KBase P k) (hstep : sys.KStep P k) :
    ∀ n s, sys.ReachN n s → P s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hreach
    by_cases hlt : n < k
    · exact hbase n hlt s hreach
    · have hge : k ≤ n := Nat.le_of_not_lt hlt
      rcases hreach.exists_trace with ⟨tr, rfl⟩
      let p : sys.Path k := tr.suffixPath k hge
      have hprem : ∀ i : Fin k, P (p.states i.castSucc) := by
        intro i
        have hidx_lt : n - k + i.val < n := by omega
        have hreach_i : sys.ReachN (n - k + i.val) (p.states i.castSucc) := by
          exact tr.reachN_at ⟨n - k + i.val, by omega⟩
        exact ih (n - k + i.val) hidx_lt (p.states i.castSucc) hreach_i
      have hlast : P p.last := hstep p hprem
      simpa [p, Trace.suffixPath_last] using hlast

/-- **`k`-Induction Soundness (general predicate `P`)**:
`k`-step base + `k`-step inductive step implies `∀ s, sys.Reach s → P s`. -/
theorem k_induction_always {sys : TransSys} {P : sys.State → Prop} {k : Nat}
    (hbase : sys.KBase P k) (hstep : sys.KStep P k) :
    ∀ s, sys.Reach s → P s := by
  intro s hreach
  rcases hreach.exists_reachN with ⟨n, hn⟩
  exact k_induction_reachN hbase hstep n s hn

/-- **`k`-Induction Soundness for `sys.Property`**:
`Init` + `k`-step base + `k`-step inductive step implies `∀ s, sys.Reach s → sys.Property s`. -/
theorem k_induction_sound {sys : TransSys} {k : Nat}
    (hbase : sys.KBase sys.Property k)
    (hstep : sys.KStep sys.Property k) :
    ∀ s, sys.Reach s → sys.Property s :=
  k_induction_always hbase hstep

/-- **`k`-Induction Soundness (trace-based formulation)**:
if every `< k`-step trace starting from `Init` ends in `sys.Property` and every `k`-step
path preserves `sys.Property`, then `∀ s, sys.Reach s → sys.Property s`. -/
theorem k_induction_trace_sound {sys : TransSys} {k : Nat}
    (hbase : sys.KBaseTrace sys.Property k)
    (hstep : sys.KStep sys.Property k) :
    ∀ s, sys.Reach s → sys.Property s :=
  k_induction_sound (kBase_iff_kBaseTrace.mpr hbase) hstep

/-- **Strengthened `k`-Induction Soundness**:
using a `k`-inductive invariant `I` that implies `sys.Property`. -/
theorem k_induction_with_inv_sound {sys : TransSys} {I : sys.State → Prop} {k : Nat}
    (hbase : sys.KBase I k)
    (hstep : sys.KStep I k)
    (hsafe : ∀ s, I s → sys.Property s) :
    ∀ s, sys.Reach s → sys.Property s :=
  fun s hreach => hsafe s (k_induction_always hbase hstep s hreach)

/-- Standard 1-induction is a special case of `k`-induction with `k = 1`. -/
theorem one_induction_of_inductiveInv {sys : TransSys} {I : sys.State → Prop}
    (hinv : sys.IsInductiveInv I) :
    sys.KBase I 1 ∧ sys.KStep I 1 := by
  constructor
  · intro m hm s hreach
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0
    cases hreach with
    | zero hi => exact hinv.init s hi
  · intro p hprem
    have h0 : I (p.states ⟨0, by omega⟩) := hprem ⟨0, Nat.zero_lt_one⟩
    have htr : sys.Trans (p.states ⟨0, by omega⟩) (p.states ⟨1, by omega⟩) :=
      p.step_ok ⟨0, Nat.zero_lt_one⟩
    exact hinv.step _ _ h0 htr

end TransSys
end VmcProto
