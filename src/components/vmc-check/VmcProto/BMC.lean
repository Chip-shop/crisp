import VmcProto.CoreSV

/-!
# Bounded Model Checking (BMC) Refutation Soundness

Proves that a valid `k`-step counterexample trace refutes global safety
`∀ s, sys.Reach s → sys.Property s`, and conversely that any reachable safety
violation yields a finite counterexample trace (constructively).
-/

namespace VmcProto
namespace TransSys

/-- A `k`-step BMC counterexample: a valid `k`-step trace whose final state
violates `sys.Property`. -/
structure Counterexample (sys : TransSys) (k : Nat) where
  /-- Valid `k`-step execution trace from `Init`. -/
  trace : sys.Trace k
  /-- The final state violates the safety property. -/
  bad : ¬ sys.Property trace.last

/-- **BMC Refutation Soundness**:
a `k`-step counterexample trace proves `¬ (∀ s, sys.Reach s → sys.Property s)`. -/
theorem bmc_refutation_sound {sys : TransSys} {k : Nat}
    (cex : sys.Counterexample k) :
    ¬ (∀ s, sys.Reach s → sys.Property s) := by
  intro hsafe
  exact cex.bad (hsafe cex.trace.last cex.trace.reach_last)

/-- **BMC Refutation Soundness (interior violation)**:
if any state `tr.states i` along a valid `k`-step trace violates `sys.Property`,
then `¬ (∀ s, sys.Reach s → sys.Property s)`. -/
theorem bmc_refutation_at_step_sound {sys : TransSys} {k : Nat}
    (tr : sys.Trace k) (i : Fin (k + 1)) (hbad : ¬ sys.Property (tr.states i)) :
    ¬ (∀ s, sys.Reach s → sys.Property s) := by
  intro hsafe
  exact hbad (hsafe (tr.states i) (tr.reach_at i))

/-- Constructive relative completeness of BMC for safety violations:
any reachable violating state has a finite `k`-step counterexample trace. -/
theorem exists_violation_iff_exists_cex {sys : TransSys} :
    (∃ s, sys.Reach s ∧ ¬ sys.Property s) ↔ ∃ k, Nonempty (sys.Counterexample k) := by
  constructor
  · rintro ⟨s, hreach, hbad⟩
    rcases (reach_iff_exists_trace.mp hreach) with ⟨k, tr, rfl⟩
    exact ⟨k, ⟨⟨tr, hbad⟩⟩⟩
  · rintro ⟨_, ⟨cex⟩⟩
    exact ⟨cex.trace.last, cex.trace.reach_last, cex.bad⟩

end TransSys
end VmcProto
