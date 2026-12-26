import VmcCheck.Encode
import VmcCheck.DratElab

/-!
# Verified inductive-invariant and `k`-induction certificate checkers

Each proof obligation is a CNF produced by `VmcCheck.Encode` and refuted by a checked proof.
For every obligation an `*_unsat_iff` theorem shows that the CNF is unsatisfiable *exactly* when
the obligation holds, so the encoding loses nothing.
-/

namespace VmcCheck

open VmcProto

/-! ## Realizing paths -/

/-- A family of blocks with `V` in the even blocks and `U` in the odd blocks. -/
def weave (V U : Nat → Valuation) : Nat → Valuation :=
  fun n => if n % 2 = 0 then V (n / 2) else U (n / 2)

theorem weave_even (V U : Nat → Valuation) : (fun t => weave V U (2 * t)) = V := by
  funext t
  have h1 : 2 * t % 2 = 0 := by omega
  have h2 : 2 * t / 2 = t := by omega
  simp [weave, h1, h2]

theorem weave_odd (V U : Nat → Valuation) : (fun t => weave V U (2 * t + 1)) = U := by
  funext t
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [weave, h1, h2]

/-- A path CNF with side conditions is satisfiable iff some path meets the side conditions. -/
theorem path_exists_sat {N : Nat} {a inv : Aiger} (e : EncOk N a inv) {m : Nat} {f : Cnf}
    {Q : (Nat → Valuation) → (Nat → Valuation) → Prop}
    (h : ∀ w vs, Rel N w vs →
      (CnfSat w f ↔ Q (fun t => vs (2 * t)) (fun t => vs (2 * t + 1)))) :
    (∃ w, CnfSat w (pathCnf N a inv m ++ f)) ↔ ∃ V U, PathSem a inv m V U ∧ Q V U := by
  rw [exists_sat_iff (Nat.zero_lt_of_lt e.fa.2) (P := fun vs =>
    PathSem a inv m (fun t => vs (2 * t)) (fun t => vs (2 * t + 1)) ∧
      Q (fun t => vs (2 * t)) (fun t => vs (2 * t + 1)))
    (fun w vs hr => by rw [cnfSat_append, pathCnf_sat hr e, h w vs hr])]
  constructor
  · rintro ⟨vs, hv⟩; exact ⟨_, _, hv⟩
  · rintro ⟨V, U, hv⟩
    refine ⟨weave V U, ?_⟩
    rw [weave_even, weave_odd]; exact hv

/-- Every execution path, with a chosen valuation in its last state, is a model of the path
encoding. -/
theorem path_realize {a inv : Aiger} (hinv : invOk a inv = true) {now : Nat → Bool} {k : Nat}
    (p : (a.sysIf now).Path k) {v : Valuation} (hv : a.Consistent v) (hl : a.stateOf v = p.last) :
    ∃ V U, PathSem a inv k V U ∧ (∀ t (h : t < k + 1), a.stateOf (V t) = p.states ⟨t, h⟩) ∧
      V k = v := by
  have hstep : ∀ t : Nat, ∃ x : Valuation, ∀ h : t < k, a.Consistent x ∧
      a.stateOf x = p.states ⟨t, by omega⟩ ∧ a.ConstraintsHold x ∧
      p.states ⟨t + 1, by omega⟩ = a.nextOf x := by
    intro t
    by_cases h : t < k
    · obtain ⟨x, hx⟩ := p.step_ok ⟨t, h⟩
      exact ⟨x, fun _ => hx⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  obtain ⟨W, hW⟩ := Classical.axiomOfChoice hstep
  let V : Nat → Valuation := fun t => if t < k then W t else v
  have hVlt : ∀ t, t < k → V t = W t := fun t h => by simp [V, h]
  have hVk : V k = v := by simp [V]
  have hst : ∀ t (h : t < k + 1), a.stateOf (V t) = p.states ⟨t, h⟩ := by
    intro t h
    by_cases hlt : t < k
    · rw [hVlt t hlt]; exact (hW t hlt).2.1
    · obtain rfl : t = k := by omega
      rw [hVk]; exact hl
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice (fun t => inv_exists hinv (a.stateOf (V t)))
  refine ⟨V, U, ⟨?_, fun t _ => (hU t).1, fun t _ => (hU t).2, ?_, ?_⟩, hst, hVk⟩
  · intro t ht
    by_cases hlt : t < k
    · rw [hVlt t hlt]; exact (hW t hlt).1
    · obtain rfl : t = k := by omega
      rw [hVk]; exact hv
  · intro t ht; rw [hVlt t ht]; exact (hW t ht).2.2.1
  · intro t ht
    rw [hst (t + 1) (by omega), hVlt t ht]; exact (hW t ht).2.2.2

/-- Conversely, a model of the path encoding is an execution path. -/
def PathSem.toPath {a inv : Aiger} {m : Nat} {V U : Nat → Valuation} (p : PathSem a inv m V U)
    (now : Nat → Bool) : (a.sysIf now).Path m where
  states i := a.stateOf (V i.val)
  step_ok i := ⟨V i.val, p.cons _ (Nat.le_of_lt i.isLt), rfl, p.constr _ i.isLt, p.step _ i.isLt⟩

/-- The invariant outputs in a frame decide the invariant in that frame's state. -/
theorem PathSem.inv_iff {a inv : Aiger} (hinv : invOk a inv = true) {m : Nat}
    {V U : Nat → Valuation} (p : PathSem a inv m V U) {t : Nat} (ht : t ≤ m) :
    (∀ o ∈ inv.outputs.toList, litVal (U t) o = true) ↔ InvHolds a inv (a.stateOf (V t)) := by
  simpa using (invHolds_iff hinv (p.icons t ht) (p.link t ht)).symm

/-! ## Obligations -/

/-- Reset state in frame `0`. -/
def initCnf (N : Nat) (a : Aiger) : Cnf := unitsCnf N 0 (initLits a)

/-- The invariant holds in frame `t`. -/
def invCnf (N : Nat) (inv : Aiger) (t : Nat) : Cnf := unitsCnf N (2 * t + 1) inv.outputs.toList

/-- The invariant is violated in frame `t`. -/
def notInvCnf (N : Nat) (inv : Aiger) (t : Nat) : Cnf :=
  [inv.outputs.toList.map fun l => neg (sh N (2 * t + 1) l)]

/-- A bad literal is true in frame `t`; the constraints selected by `now` are assumed. -/
def badCnf (N : Nat) (a : Aiger) (now : Nat → Bool) (t : Nat) : Cnf :=
  unitsCnf N (2 * t) (a.constraints.toList.filter now) ++
    [a.badLits.map (sh N (2 * t))]

/-- Obligation `Init ⇒ I`. -/
def initObl (N : Nat) (a inv : Aiger) : Cnf :=
  pathCnf N a inv 0 ++ (initCnf N a ++ notInvCnf N inv 0)

/-- Obligation `I ∧ T ⇒ I'`. -/
def stepObl (N : Nat) (a inv : Aiger) : Cnf :=
  pathCnf N a inv 1 ++ (invCnf N inv 0 ++ notInvCnf N inv 1)

/-- Obligation of the `k`-induction step: on a `k`-step path with `I` everywhere and no bad
state in frames `< k`, frame `k` is not bad.  For `k = 0` this is `I ⇒ ¬Bad`. -/
def kStepObl (N : Nat) (a inv : Aiger) (now : Nat → Bool) (k : Nat) : Cnf :=
  pathCnf N a inv k ++ ((List.range (k + 1)).flatMap (invCnf N inv) ++
    ((List.range k).flatMap (fun t => noneCnf N (2 * t) a.badLits) ++ badCnf N a now k))

/-- Obligation `I ⇒ ¬Bad`. -/
def safeObl (N : Nat) (a inv : Aiger) (now : Nat → Bool) : Cnf := kStepObl N a inv now 0

/-- Obligation of the `k`-induction base case at depth `m`: no bad state after exactly `m` steps
from reset, along states satisfying `I`. -/
def baseObl (N : Nat) (a inv : Aiger) (now : Nat → Bool) (m : Nat) : Cnf :=
  pathCnf N a inv m ++ (initCnf N a ++ ((List.range (m + 1)).flatMap (invCnf N inv) ++
    badCnf N a now m))

section
variable {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
include h

theorem initCnf_sat {a : Aiger} (ha : Fits N a) :
    CnfSat w (initCnf N a) ↔ a.InitState (a.stateOf (vs 0)) := by
  rw [initCnf, unitsCnf_sat h (initLits_fits ha), initLits_sat]

theorem invCnf_sat {inv : Aiger} (hi : Fits N inv) (t : Nat) :
    CnfSat w (invCnf N inv t) ↔ ∀ o ∈ inv.outputs.toList, litVal (vs (2 * t + 1)) o = true :=
  unitsCnf_sat h fun _ hl => fits_used hi (inv.output_used (Array.mem_toList_iff.mp hl))

theorem notInvCnf_sat {inv : Aiger} (hi : Fits N inv) (t : Nat) :
    CnfSat w (notInvCnf N inv t) ↔
      ¬ ∀ o ∈ inv.outputs.toList, litVal (vs (2 * t + 1)) o = true := by
  rw [notInvCnf, cnfSat_cons, someFalse_sat h fun _ hl =>
    fits_used hi (inv.output_used (Array.mem_toList_iff.mp hl))]
  simp only [cnfSat_nil, and_true]

theorem noBadCnf_sat {a : Aiger} (ha : Fits N a) (b : Nat) :
    CnfSat w (noneCnf N b a.badLits) ↔ ¬ a.BadHolds (vs b) :=
  noneCnf_sat h fun _ hl => fits_used ha (a.bad_used hl)

theorem badCnf_sat {a : Aiger} (ha : Fits N a) (now : Nat → Bool) (t : Nat) :
    CnfSat w (badCnf N a now t) ↔
      a.NowHold now (vs (2 * t)) ∧ a.BadHolds (vs (2 * t)) := by
  rw [badCnf, cnfSat_append, cnfSat_cons,
    someClause_sat h fun _ hl => fits_used ha (a.bad_used hl)]
  rw [unitsCnf_sat h fun l hl =>
    fits_used ha (a.constraint_used (Array.mem_toList_iff.mp (List.mem_filter.mp hl).1))]
  simp [Aiger.NowHold, Aiger.BadHolds]

end

/-- A path of zero steps. -/
def singlePath {sys : TransSys} (s : sys.State) : sys.Path 0 := ⟨fun _ => s, fun i => i.elim0⟩

/-- A path of one step. -/
def pairPath {sys : TransSys} {s s' : sys.State} (h : sys.Trans s s') : sys.Path 1 where
  states i := if i.val = 0 then s else s'
  step_ok i := by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    simpa using h

theorem state_valuation {a inv : Aiger} {N : Nat} (e : EncOk N a inv) (s : a.State) :
    ∃ v, a.Consistent v ∧ a.stateOf v = s := by
  obtain ⟨v, h1, h2, _⟩ := Aiger.wf_exists e.fa.1 s (fun _ => false)
  exact ⟨v, h1, h2⟩

/-- **Tseitin equisatisfiability, initiation.** -/
theorem initObl_unsat_iff {N : Nat} {a inv : Aiger} (e : EncOk N a inv) :
    Unsat (initObl N a inv) ↔ ∀ s, a.InitState s → InvHolds a inv s := by
  rw [unsat_iff_not_exists, initObl, path_exists_sat e (Q := fun V U =>
    a.InitState (a.stateOf (V 0)) ∧ ¬ ∀ o ∈ inv.outputs.toList, litVal (U 0) o = true)
    (fun w vs h => by rw [cnfSat_append, initCnf_sat h e.fa, notInvCnf_sat h e.fi])]
  constructor
  · intro H s hs
    refine Classical.byContradiction fun hi => H ?_
    obtain ⟨v, hv, rfl⟩ := state_valuation e s
    obtain ⟨V, U, p, hst, rfl⟩ :=
      path_realize e.inv (singlePath (sys := a.sysIf (Aiger.sel false)) (a.stateOf v)) hv rfl
    exact ⟨V, U, p, hs, fun ho => hi ((p.inv_iff e.inv (Nat.le_refl 0)).mp ho)⟩
  · rintro H ⟨V, U, p, hs, hi⟩
    exact hi ((p.inv_iff e.inv (Nat.le_refl 0)).mpr (H _ hs))

/-- **Tseitin equisatisfiability, consecution.** -/
theorem stepObl_unsat_iff {N : Nat} {a inv : Aiger} (e : EncOk N a inv) :
    Unsat (stepObl N a inv) ↔
      ∀ s s', InvHolds a inv s → a.Step s s' → InvHolds a inv s' := by
  rw [unsat_iff_not_exists, stepObl, path_exists_sat e (Q := fun _ U =>
    (∀ o ∈ inv.outputs.toList, litVal (U 0) o = true) ∧
      ¬ ∀ o ∈ inv.outputs.toList, litVal (U 1) o = true)
    (fun w vs h => by rw [cnfSat_append, invCnf_sat h e.fi, notInvCnf_sat h e.fi])]
  constructor
  · intro H s s' hs ht
    refine Classical.byContradiction fun hi => H ?_
    obtain ⟨v, hv, rfl⟩ := state_valuation e s'
    obtain ⟨V, U, p, hst, rfl⟩ :=
      path_realize e.inv (pairPath (sys := a.sysIf (Aiger.sel false)) ht) hv rfl
    refine ⟨V, U, p, (p.inv_iff e.inv (by omega)).mpr ?_,
      fun ho => hi ((p.inv_iff e.inv (Nat.le_refl 1)).mp ho)⟩
    rw [hst 0 (by omega)]; exact hs
  · rintro H ⟨V, U, p, hs, hi⟩
    exact hi ((p.inv_iff e.inv (Nat.le_refl 1)).mpr
      (H _ _ ((p.inv_iff e.inv (by omega)).mp hs) ((p.toPath (Aiger.sel false)).step_ok ⟨0, by omega⟩)))

/-- The invariant in every frame up to `m`. -/
theorem invRange_sat {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
    {inv : Aiger} (hi : Fits N inv) (m : Nat) :
    CnfSat w ((List.range (m + 1)).flatMap (invCnf N inv)) ↔
      ∀ t ≤ m, ∀ o ∈ inv.outputs.toList, litVal (vs (2 * t + 1)) o = true := by
  simp only [cnfSat_flatMap, List.mem_range, invCnf_sat h hi, Nat.lt_succ_iff]

/-- Meaning of the `k`-induction step obligation. -/
theorem kStepObl_sat {N : Nat} {a inv : Aiger} (e : EncOk N a inv) (now : Nat → Bool) (k : Nat) :
    (∃ w, CnfSat w (kStepObl N a inv now k)) ↔ ∃ V U, PathSem a inv k V U ∧
      (∀ t ≤ k, ∀ o ∈ inv.outputs.toList, litVal (U t) o = true) ∧
      (∀ t < k, ¬ a.BadHolds (V t)) ∧
      a.NowHold now (V k) ∧ a.BadHolds (V k) :=
  path_exists_sat e (Q := fun V U => (∀ t ≤ k, ∀ o ∈ inv.outputs.toList, litVal (U t) o = true) ∧
      (∀ t < k, ¬ a.BadHolds (V t)) ∧
      a.NowHold now (V k) ∧ a.BadHolds (V k)) (fun w vs h => by
    rw [cnfSat_append, cnfSat_append, invRange_sat h e.fi, badCnf_sat h e.fa, cnfSat_flatMap]
    simp only [List.mem_range, noBadCnf_sat h e.fa])

/-- **`k`-induction step.**  An unsatisfiable obligation proves the inductive step for paths of
the transition system. -/
theorem kStepObl_sound {N : Nat} {a inv : Aiger} (e : EncOk N a inv) {now : Nat → Bool} {k : Nat}
    (hu : Unsat (kStepObl N a inv now k)) (p : (a.sysIf now).Path k)
    (hi : ∀ i, InvHolds a inv (p.states i))
    (hb : ∀ i : Fin k, a.NoBadIf now (p.states i.castSucc)) : a.NoBadIf now p.last := by
  intro v hv hst hc hbad
  obtain ⟨V, U, q, hs, rfl⟩ := path_realize e.inv p hv hst
  refine (unsat_iff_not_exists _).mp hu ((kStepObl_sat e now k).mpr
    ⟨V, U, q, fun t ht => (q.inv_iff e.inv ht).mpr ?_, fun t ht => ?_, hc, hbad⟩)
  · rw [hs t (by omega)]; exact hi _
  · exact hb ⟨t, ht⟩ (V t) (q.cons t (by omega)) (hs t (by omega)) (fun l hl _ => q.constr t ht l hl)

/-- **Tseitin equisatisfiability, safety.** -/
theorem safeObl_unsat_iff {N : Nat} {a inv : Aiger} (e : EncOk N a inv) (now : Nat → Bool) :
    Unsat (safeObl N a inv now) ↔ ∀ s, InvHolds a inv s → a.NoBadIf now s := by
  constructor
  · intro hu s hs
    exact kStepObl_sound e hu (singlePath (sys := a.sysIf now) s) (fun _ => hs) (fun i => i.elim0)
  · intro H
    rw [unsat_iff_not_exists, safeObl, kStepObl_sat e]
    rintro ⟨V, U, p, hi, _, hc, hb⟩
    exact H _ ((p.inv_iff e.inv (Nat.le_refl 0)).mp (hi 0 (Nat.le_refl 0))) _
      (p.cons 0 (Nat.le_refl 0)) rfl hc hb

/-- **Tseitin equisatisfiability, `k`-induction base case.** -/
theorem baseObl_unsat_iff {N : Nat} {a inv : Aiger} (e : EncOk N a inv) (now : Nat → Bool) (m : Nat) :
    Unsat (baseObl N a inv now m) ↔ ∀ tr : (a.sysIf now).Trace m,
      (∀ i, InvHolds a inv (tr.states i)) → a.NoBadIf now tr.last := by
  rw [unsat_iff_not_exists, baseObl, path_exists_sat e (Q := fun V U =>
    a.InitState (a.stateOf (V 0)) ∧
      (∀ t ≤ m, ∀ o ∈ inv.outputs.toList, litVal (U t) o = true) ∧
      a.NowHold now (V m) ∧ a.BadHolds (V m)) (fun w vs h => by
    rw [cnfSat_append, cnfSat_append, initCnf_sat h e.fa, invRange_sat h e.fi, badCnf_sat h e.fa])]
  constructor
  · intro H tr hi v hv hst hc hb
    obtain ⟨V, U, q, hs, rfl⟩ := path_realize e.inv tr.toPath hv hst
    refine H ⟨V, U, q, ?_, fun t ht => (q.inv_iff e.inv ht).mpr ?_, hc, hb⟩
    · rw [hs 0 (by omega)]; exact tr.init_ok
    · rw [hs t (by omega)]; exact hi _
  · rintro H ⟨V, U, p, h0, hi, hc, hb⟩
    exact H ⟨p.toPath now, h0⟩
      (fun i => (p.inv_iff e.inv (Nat.lt_succ_iff.mp i.isLt)).mp (hi _ (Nat.lt_succ_iff.mp i.isLt)))
      (V m) (p.cons m (Nat.le_refl m)) rfl hc hb

/-! ## Certificate checkers -/

/-- Block size used for `a` with invariant `inv`. -/
def blockSize (a inv : Aiger) : Nat := max a.maxVar inv.maxVar + 1

/-- Structural preconditions: well-formed circuits, matching interface, and at least one
bad-state literal (a circuit without a property is never reported safe). -/
def certOk (a inv : Aiger) : Bool := a.wf && invOk a inv && !a.badLits.isEmpty

theorem certOk_enc {a inv : Aiger} (h : certOk a inv = true) : EncOk (blockSize a inv) a inv := by
  simp only [certOk, Bool.and_eq_true] at h
  have hi := h.1.2
  simp only [invOk, Bool.and_eq_true] at hi
  exact ⟨⟨h.1.1, by unfold blockSize; omega⟩, ⟨hi.1.1, by unfold blockSize; omega⟩, h.1.2⟩

/-- The certificate parts showing that `inv` is an inductive invariant. -/
def checkInvariant (N : Nat) (a inv : Aiger) (pfInit pfStep : UnsatProof) : Bool :=
  checkUnsat (initObl N a inv) pfInit && checkUnsat (stepObl N a inv) pfStep

/-- **Verified invariants are inductive** in the sense of Wave 1. -/
theorem checkInvariant_sound {N : Nat} {a inv : Aiger} (e : EncOk N a inv)
    {pfInit pfStep : UnsatProof} (h : checkInvariant N a inv pfInit pfStep = true)
    (now : Nat → Bool) : (a.sysIf now).IsInductiveInv (InvHolds a inv) := by
  simp only [checkInvariant, Bool.and_eq_true] at h
  exact ⟨(initObl_unsat_iff e).mp (checkUnsat_sound h.1),
    (stepObl_unsat_iff e).mp (checkUnsat_sound h.2)⟩

theorem checkInvariant_always {N : Nat} {a inv : Aiger} (e : EncOk N a inv)
    {pfInit pfStep : UnsatProof} (h : checkInvariant N a inv pfInit pfStep = true) :
    ∀ s, a.toTransSys.Reach s → InvHolds a inv s := by
  have hI := checkInvariant_sound e h (Aiger.sel false)
  exact TransSys.inductive_invariant_always (sys := a.toTransSys) ⟨hI.init, hI.step⟩

/-- Inductive-invariant certificate checker, for any selection of constraints. -/
def checkIndCert (now : Nat → Bool) (a inv : Aiger) (pfInit pfStep pfSafe : UnsatProof) : Bool :=
  let N := blockSize a inv
  certOk a inv && checkInvariant N a inv pfInit pfStep &&
    checkUnsat (safeObl N a inv now) pfSafe

theorem checkIndCert_sound {now : Nat → Bool} {a inv : Aiger} {pfInit pfStep pfSafe : UnsatProof}
    (h : checkIndCert now a inv pfInit pfStep pfSafe = true) : (a.sysIf now).Safe := by
  simp only [checkIndCert, Bool.and_eq_true] at h
  have e := certOk_enc h.1.1
  exact TransSys.inductive_invariant_sound (checkInvariant_sound e h.1.2 now)
    ((safeObl_unsat_iff e now).mp (checkUnsat_sound h.2))

/-- **Inductive-invariant certificate checker**: `Init ⇒ I`, `I ∧ T ⇒ I'`, `I ⇒ ¬Bad`. -/
def checkAigerIndCert (a inv : Aiger) (pfInit pfStep pfSafe : UnsatProof) : Bool :=
  checkIndCert (Aiger.sel false) a inv pfInit pfStep pfSafe

/-- **End-to-end soundness of inductive-invariant certificates.** -/
theorem checkAigerIndCert_sound {a inv : Aiger} {pfInit pfStep pfSafe : UnsatProof}
    (h : checkAigerIndCert a inv pfInit pfStep pfSafe = true) : a.toTransSys.Safe :=
  a.safe_of_sel (strict := false) <| checkIndCert_sound h

/-- `k`-induction certificate checker, for any selection of constraints.  `inv` is an inductive
invariant that strengthens the induction; a circuit without outputs gives plain `k`-induction. -/
def checkKCert (now : Nat → Bool) (a inv : Aiger) (pfInit pfStep : UnsatProof)
    (pfBase : List UnsatProof) (pfKStep : UnsatProof) : Bool :=
  let N := blockSize a inv
  let k := pfBase.length
  certOk a inv && !pfBase.isEmpty && checkInvariant N a inv pfInit pfStep &&
    (List.range k).all (fun m => checkUnsat (baseObl N a inv now m) (pfBase.getD m default)) &&
    checkUnsat (kStepObl N a inv now k) pfKStep

theorem checkKCert_sound {now : Nat → Bool} {a inv : Aiger} {pfInit pfStep pfKStep : UnsatProof}
    {pfBase : List UnsatProof}
    (h : checkKCert now a inv pfInit pfStep pfBase pfKStep = true) :
    (a.sysIf now).Safe := by
  simp only [checkKCert, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hc, hne⟩, hinv⟩, hbase⟩, hstep⟩ := h
  have e := certOk_enc hc
  have hI := checkInvariant_sound e hinv now
  have halways := TransSys.inductive_invariant_always hI
  have hk : 0 < pfBase.length := by
    cases pfBase with
    | nil => simp at hne
    | cons => simp
  refine TransSys.k_induction_with_inv_sound (k := pfBase.length)
    (I := fun s => InvHolds a inv s ∧ a.NoBadIf now s) ?_ ?_ (fun s hs => hs.2)
  · refine TransSys.kBase_iff_kBaseTrace.mpr fun m hm tr => ⟨halways _ tr.reach_last, ?_⟩
    exact (baseObl_unsat_iff e now m).mp (checkUnsat_sound (hbase m hm)) tr
      (fun i => halways _ (tr.reach_at i))
  · intro p hp
    -- the invariant extends to the last state by consecution
    have hlast : InvHolds a inv p.last := by
      have := hI.step _ _ (hp ⟨pfBase.length - 1, by omega⟩).1 (p.step_ok ⟨_, by omega⟩)
      have hx : (⟨pfBase.length - 1, by omega⟩ : Fin pfBase.length).succ
          = Fin.last pfBase.length := by apply Fin.ext; simp; omega
      rwa [hx] at this
    refine ⟨hlast, kStepObl_sound e (checkUnsat_sound hstep) p (fun i => ?_) (fun i => (hp i).2)⟩
    by_cases hi : i.val < pfBase.length
    · exact (hp ⟨i.val, hi⟩).1
    · have : i = Fin.last pfBase.length := by apply Fin.ext; simp; omega
      rw [this]; exact hlast

/-- **`k`-induction certificate checker**; `k` is the number of base-case proofs. -/
def checkAigerKIndCert (a inv : Aiger) (pfInit pfStep : UnsatProof) (pfBase : List UnsatProof)
    (pfKStep : UnsatProof) : Bool :=
  checkKCert (Aiger.sel false) a inv pfInit pfStep pfBase pfKStep

/-- **End-to-end soundness of `k`-induction certificates.** -/
theorem checkAigerKIndCert_sound {a inv : Aiger} {pfInit pfStep pfKStep : UnsatProof}
    {pfBase : List UnsatProof}
    (h : checkAigerKIndCert a inv pfInit pfStep pfBase pfKStep = true) :
    a.toTransSys.Safe :=
  a.safe_of_sel (strict := false) <| checkKCert_sound h

/-- The invariant with no outputs, i.e. `True`. -/
def trueInv (a : Aiger) : Aiger where
  maxVar := a.numLatches
  inputs := (Array.range a.numLatches).map (· + 1)
  latches := #[]
  outputs := #[]
  ands := #[]

end VmcCheck
