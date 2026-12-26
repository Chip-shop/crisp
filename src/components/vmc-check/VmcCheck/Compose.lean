import VmcCheck.Induction

/-!
# Verified compositional certificate checkers

A submodule circuit is related to the top circuit by a port map: every submodule latch is a
(possibly complemented) top latch or a constant, and every submodule input is a literal of the
top circuit.  The submodule's assumptions are its AIGER invariant constraints and its guarantee
is that its bad literals are false.

* `checkAigerHierCert`: hierarchical assume-guarantee, through Wave 1's
  `veval_local_proof_lifting_sound`.
* `checkAigerCircCert`: circular assume-guarantee between two submodules, through Wave 1's
  `mcmillan_circular_ag_sound`.

The refinement and discharge obligations are again CNFs refuted by checked proofs, so the
submodule may be synthesized independently of the top circuit.
-/

namespace VmcCheck

open VmcProto

/-- How a submodule sits inside the top circuit.  `latch[k] = (i, b)`: submodule latch `k` is top
latch `i`, complemented if `b`; an index `i` beyond the top latches denotes the constant `b`.
`input[k]` is the top literal that drives submodule input `k`. -/
structure PortMap where
  latch : Array (Nat × Bool)
  input : Array Nat
deriving Repr, Inhabited, DecidableEq

namespace PortMap

def latchAt (m : PortMap) (k : Nat) : Nat × Bool := m.latch.getD k (0, false)
def inputAt (m : PortMap) (k : Nat) : Nat := m.input.getD k 0

/-- Projection of top states to submodule states. -/
def proj (m : PortMap) (top sub : Aiger) (s : top.State) : sub.State := fun k =>
  (if h : (m.latchAt k).1 < top.numLatches then s ⟨_, h⟩ else false) ^^ (m.latchAt k).2

/-- Complement `l` if `b`. -/
def flip (l : Nat) (b : Bool) : Nat := if b then neg l else l

/-- Top literal for the current value of submodule latch `k`. -/
def curLit (m : PortMap) (top : Aiger) (k : Nat) : Nat :=
  flip (if (m.latchAt k).1 < top.numLatches then 2 * top.latchVar (m.latchAt k).1 else 0)
    (m.latchAt k).2

/-- Top literal for the next value of submodule latch `k`. -/
def nextLit (m : PortMap) (top : Aiger) (k : Nat) : Nat :=
  flip (if (m.latchAt k).1 < top.numLatches then top.latchNext (m.latchAt k).1 else 0)
    (m.latchAt k).2

theorem litVal_flip (v : Valuation) (l : Nat) (b : Bool) :
    litVal v (flip l b) = (litVal v l ^^ b) := by
  cases b <;> simp [flip]

theorem curLit_val {top : Aiger} (sub : Aiger) (m : PortMap) {v : Valuation} (h : v 0 = false)
    (k : Fin sub.numLatches) :
    litVal v (m.curLit top k) = m.proj top sub (top.stateOf v) k := by
  simp only [curLit, litVal_flip, proj]
  split <;> simp [Aiger.stateOf, litVal, h]

theorem nextLit_val {top : Aiger} (sub : Aiger) (m : PortMap) {v : Valuation} (h : v 0 = false)
    (k : Fin sub.numLatches) :
    litVal v (m.nextLit top k) = m.proj top sub (top.nextOf v) k := by
  simp only [nextLit, litVal_flip, proj]
  split <;> simp [Aiger.nextOf, litVal, h]

/-- Shape check: sizes match and the driving literals exist in the top circuit. -/
def ok (m : PortMap) (top sub : Aiger) : Bool :=
  m.latch.size == sub.numLatches && m.input.size == sub.numInputs &&
    (List.range sub.numInputs).all fun k => decide (m.inputAt k / 2 ≤ top.maxVar)

/-- A submodule valuation driven by the top valuation `v`. -/
structure Drives (m : PortMap) (top sub : Aiger) (v u : Valuation) : Prop where
  cons : sub.Consistent u
  state : sub.stateOf u = m.proj top sub (top.stateOf v)
  input : ∀ k < sub.numInputs, u (sub.inputVar k) = litVal v (m.inputAt k)

theorem drives_exists {top sub : Aiger} (m : PortMap) (h : sub.wf = true) (v : Valuation) :
    ∃ u, m.Drives top sub v u := by
  obtain ⟨u, h1, h2, h3⟩ := Aiger.wf_exists h (m.proj top sub (top.stateOf v))
    (fun k => litVal v (m.inputAt k))
  exact ⟨u, h1, h2, fun k hk => congrFun h3 ⟨k, hk⟩⟩

end PortMap

/-! ## Encoding

Blocks: `0` top circuit, `1` top invariant, `2` the submodule under consideration, `3` the other
submodule, `4` auxiliary difference variables. -/

/-- Submodule in block `b`, driven by the top circuit in block `0`. -/
def driveCnf (N b : Nat) (top sub : Aiger) (m : PortMap) : Cnf :=
  consCnf N b sub ++
  ((List.range sub.numLatches).flatMap fun k =>
    eqCnf (sh N b (2 * sub.latchVar k)) (sh N 0 (m.curLit top k))) ++
  (List.range sub.numInputs).flatMap fun k =>
    eqCnf (sh N b (2 * sub.inputVar k)) (sh N 0 (m.inputAt k))

/-- One top frame with its invariant and constraints, and both submodules driven by it. -/
def viewCnf (N : Nat) (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : Cnf :=
  pathCnf N top inv 0 ++ (invCnf N inv 0 ++ (unitsCnf N 0 top.constraints.toList ++
    (driveCnf N 2 top m₁ p₁ ++ driveCnf N 3 top m₂ p₂)))

/-- Violation of the simulation: a constraint of the submodule fails, or some latch's next value
differs from the mapped top latch.  Difference variable `k` implies that latch `k` differs. -/
def mismatchCnf (N : Nat) (top sub : Aiger) (m : PortMap) : Cnf :=
  (sub.constraints.toList.map (fun l => neg (sh N 2 l)) ++
    (List.range sub.numLatches).map (fun k => sh N 4 (2 * k))) ::
  (List.range sub.numLatches).flatMap fun k =>
    let x := sh N 2 (sub.latchNext k)
    let y := sh N 0 (m.nextLit top k)
    let d := sh N 4 (2 * k)
    [[neg d, x, y], [neg d, neg x, neg y]]

/-- Simulation obligation for `m₁`, given that the other submodule's guarantee holds now. -/
def simObl (N : Nat) (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : Cnf :=
  viewCnf N top inv m₁ m₂ p₁ p₂ ++ (noneCnf N 3 m₂.badLits ++ mismatchCnf N top m₁ p₁)

/-- Lifting obligation: both guarantees imply the top property. -/
def liftObl (N : Nat) (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : Cnf :=
  viewCnf N top inv m₁ m₂ p₁ p₂ ++
    (noneCnf N 2 m₁.badLits ++ (noneCnf N 3 m₂.badLits ++ [top.badLits.map (sh N 0)]))

/-- Reset obligation: a reset state of the top circuit projects to a reset state of `sub`. -/
def resetObl (N : Nat) (top sub : Aiger) (m : PortMap) : Cnf :=
  consCnf N 0 top ++ (initCnf N top ++
    [(List.range sub.numLatches).filterMap fun k =>
      (sub.latchInit k).map fun b => sh N 0 (PortMap.flip (m.curLit top k) b)])

/-- The encoding applies to submodule `sub` with map `m`. -/
structure SubOk (N : Nat) (top sub : Aiger) (m : PortMap) : Prop where
  fits : Fits N sub
  size : sub.numLatches ≤ N
  map : m.ok top sub = true

theorem flip_div (l : Nat) (b : Bool) : PortMap.flip l b / 2 = l / 2 := by
  cases b <;> simp [PortMap.flip, neg_div]

theorem curLit_fits {N : Nat} {top : Aiger} (h : Fits N top) (m : PortMap) (k : Nat) :
    m.curLit top k / 2 < N := by
  rw [PortMap.curLit, flip_div]
  split
  · exact fits_latch h ‹_›
  · have := h.2; omega

theorem nextLit_fits {N : Nat} {top : Aiger} (h : Fits N top) (m : PortMap) (k : Nat) :
    m.nextLit top k / 2 < N := by
  rw [PortMap.nextLit, flip_div]
  split
  · exact fits_used h (top.latchNext_used ‹_›)
  · have := h.2; omega

section
variable {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
include h

theorem driveCnf_sat {top sub : Aiger} {m : PortMap} (ht : Fits N top) (hs : SubOk N top sub m)
    (h0 : vs 0 0 = false) (b : Nat) :
    CnfSat w (driveCnf N b top sub m) ↔ m.Drives top sub (vs 0) (vs b) := by
  have hm := hs.map
  simp only [PortMap.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hm
  have hin : ∀ k < sub.numInputs, sub.inputVar k < N := fun k hk =>
    Nat.lt_of_le_of_lt ((Aiger.wf_range hs.fits.1).2.2.1 k hk) hs.fits.2
  simp only [driveCnf, cnfSat_append, consCnf_sat h hs.fits, cnfSat_flatMap, List.mem_range,
    eqCnf_sat]
  have e1 : ∀ k : Fin sub.numLatches,
      (litVal w (sh N b (2 * sub.latchVar k)) = litVal w (sh N 0 (m.curLit top k))) ↔
        sub.stateOf (vs b) k = m.proj top sub (top.stateOf (vs 0)) k := by
    intro k
    rw [litVal_sh h (fits_latch hs.fits k.isLt), litVal_sh h (curLit_fits ht m k), litVal_pos,
      PortMap.curLit_val sub m h0]
    rfl
  have e2 : ∀ k < sub.numInputs,
      (litVal w (sh N b (2 * sub.inputVar k)) = litVal w (sh N 0 (m.inputAt k))) ↔
        vs b (sub.inputVar k) = litVal (vs 0) (m.inputAt k) := by
    intro k hk
    have h1 := hin k hk
    have h2 := Nat.lt_of_le_of_lt (hm.2 k hk) ht.2
    rw [litVal_sh h (by omega), litVal_sh h h2, litVal_pos]
  constructor
  · rintro ⟨⟨hc, hl⟩, hi⟩
    exact ⟨hc, funext fun k => (e1 k).mp (hl k k.isLt), fun k hk => (e2 k hk).mp (hi k hk)⟩
  · rintro ⟨hc, hl, hi⟩
    exact ⟨⟨hc, fun k hk => (e1 ⟨k, hk⟩).mpr (congrFun hl ⟨k, hk⟩)⟩,
      fun k hk => (e2 k hk).mpr (hi k hk)⟩

/-- If the submodule deviates from the top circuit, the mismatch clauses are satisfiable by the
obvious choice of difference variables. -/
theorem mismatchCnf_sat {top sub : Aiger} {m : PortMap} (ht : Fits N top) (hs : SubOk N top sub m)
    (h0 : vs 0 0 = false)
    (hd : ∀ k, vs 4 k = (litVal (vs 2) (sub.latchNext k) ^^ litVal (vs 0) (m.nextLit top k)))
    (hbad : ¬ (sub.ConstraintsHold (vs 2) ∧
      m.proj top sub (top.nextOf (vs 0)) = sub.nextOf (vs 2))) :
    CnfSat w (mismatchCnf N top sub m) := by
  have hdv : ∀ k < sub.numLatches, litVal w (sh N 4 (2 * k)) = vs 4 k := by
    intro k hk
    have := hs.size
    rw [litVal_sh h (by omega), litVal_pos]
  simp only [mismatchCnf, cnfSat_cons, clauseSat_append, cnfSat_flatMap, List.mem_range]
  constructor
  · refine Classical.byContradiction fun hc => hbad ?_
    rw [not_or] at hc
    constructor
    · have := hc.1
      rw [someFalse_sat h fun l hl =>
        fits_used hs.fits (sub.constraint_used (Array.mem_toList_iff.mp hl))] at this
      simpa [Aiger.ConstraintsHold] using this
    · funext k
      have := (not_clauseSat _ _).mp hc.2 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr k.isLt, rfl⟩)
      rw [hdv k k.isLt, hd] at this
      rw [← PortMap.nextLit_val sub m h0 k]
      have := (by simpa using this : litVal (vs 2) (sub.latchNext k) = _)
      exact this.symm
  · intro k hk
    have e1 := litVal_sh h (t := 2) (fits_used hs.fits (sub.latchNext_used hk))
    have e2 := litVal_sh h (t := 0) (nextLit_fits ht m k)
    simp only [cnfSat_nil, clauseSat_cons, clauseSat_nil, litVal_neg, hdv k hk, hd, e1, e2]
    cases litVal (vs 2) (sub.latchNext k) <;> cases litVal (vs 0) (m.nextLit top k) <;> simp

end

/-- The preconditions shared by both compositional checkers. -/
structure ViewOk (N : Nat) (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : Prop where
  enc : EncOk N top inv
  s₁ : SubOk N top m₁ p₁
  s₂ : SubOk N top m₂ p₂

theorem ViewOk.symm {N : Nat} {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (h : ViewOk N top inv m₁ m₂ p₁ p₂) : ViewOk N top inv m₂ m₁ p₂ p₁ := ⟨h.enc, h.s₂, h.s₁⟩

/-- Every top frame in an invariant state, with both submodules driven by it, is a model of
`viewCnf`; `d` is the content of the auxiliary block. -/
theorem view_realize {N : Nat} {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (o : ViewOk N top inv m₁ m₂ p₁ p₂) {v u₁ u₂ : Valuation} (d : Valuation)
    (hv : top.Consistent v) (hi : InvHolds top inv (top.stateOf v)) (hc : top.ConstraintsHold v)
    (h₁ : p₁.Drives top m₁ v u₁) (h₂ : p₂.Drives top m₂ v u₂) :
    ∃ w vs, Rel N w vs ∧ vs 0 = v ∧ vs 2 = u₁ ∧ vs 3 = u₂ ∧ vs 4 = d ∧
      CnfSat w (viewCnf N top inv m₁ m₂ p₁ p₂) := by
  obtain ⟨V, U, q, _, hV⟩ :=
    path_realize o.enc.inv (singlePath (sys := top.sysIf (Aiger.sel false)) (top.stateOf v))
      hv rfl
  let vs : Nat → Valuation := fun t =>
    match t with
    | 0 => V 0
    | 1 => U 0
    | 2 => u₁
    | 3 => u₂
    | _ => d
  have hN : 0 < N := Nat.zero_lt_of_lt o.enc.fa.2
  have hr : Rel N (fun x => vs (x / N) (x % N)) vs := by
    intro t x hx
    show vs ((x + N * t) / N) ((x + N * t) % N) = vs t x
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]
  refine ⟨_, vs, hr, hV, rfl, rfl, rfl, ?_⟩
  have h0 : vs 0 0 = false := by show V 0 0 = false; rw [hV]; exact hv.1
  rw [viewCnf, cnfSat_append, cnfSat_append, cnfSat_append, cnfSat_append, pathCnf_sat hr o.enc,
    invCnf_sat hr o.enc.fi, constraintsCnf_sat hr o.enc.fa, driveCnf_sat hr o.enc.fa o.s₁ h0,
    driveCnf_sat hr o.enc.fa o.s₂ h0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => absurd ht (by omega),
      fun t ht => absurd ht (by omega)⟩ <;> obtain rfl : t = 0 := by omega
    · exact q.cons 0 (Nat.le_refl 0)
    · exact q.icons 0 (Nat.le_refl 0)
    · exact q.link 0 (Nat.le_refl 0)
  · refine (q.inv_iff o.enc.inv (Nat.le_refl 0)).mpr ?_
    rw [hV]; exact hi
  · show top.ConstraintsHold (V 0); rw [hV]; exact hc
  · show p₁.Drives top m₁ (V 0) u₁; rw [hV]; exact h₁
  · show p₂.Drives top m₂ (V 0) u₂; rw [hV]; exact h₂

/-- **Refinement**: with the simulation obligation refuted, a top step from an invariant state in
which `m₂` guarantees its property drives `m₁` through one of its own steps, and in particular
satisfies the assumptions (constraints) of `m₁`. -/
theorem simObl_sound {N : Nat} {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (o : ViewOk N top inv m₁ m₂ p₁ p₂) (hu : Unsat (simObl N top inv m₁ m₂ p₁ p₂))
    {v u₁ u₂ : Valuation} (hv : top.Consistent v) (hi : InvHolds top inv (top.stateOf v))
    (hc : top.ConstraintsHold v) (h₁ : p₁.Drives top m₁ v u₁) (h₂ : p₂.Drives top m₂ v u₂)
    (hb : ¬ m₂.BadHolds u₂) :
    m₁.ConstraintsHold u₁ ∧ p₁.proj top m₁ (top.nextOf v) = m₁.nextOf u₁ := by
  refine Classical.byContradiction fun hbad => ?_
  obtain ⟨w, vs, hr, rfl, rfl, rfl, hd, hw⟩ := view_realize o
    (fun k => litVal u₁ (m₁.latchNext k) ^^ litVal v (p₁.nextLit top k)) hv hi hc h₁ h₂
  refine hu w ?_
  rw [simObl, cnfSat_append, cnfSat_append, noBadCnf_sat hr o.s₂.fits]
  exact ⟨hw, hb, mismatchCnf_sat hr o.enc.fa o.s₁ hv.1 (fun k => congrFun hd k) hbad⟩

/-- **Lifting**: both guarantees imply the top property in invariant states. -/
theorem liftObl_sound {N : Nat} {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (o : ViewOk N top inv m₁ m₂ p₁ p₂) (hu : Unsat (liftObl N top inv m₁ m₂ p₁ p₂))
    {v u₁ u₂ : Valuation} (hv : top.Consistent v) (hi : InvHolds top inv (top.stateOf v))
    (hc : top.ConstraintsHold v) (h₁ : p₁.Drives top m₁ v u₁) (h₂ : p₂.Drives top m₂ v u₂)
    (hb₁ : ¬ m₁.BadHolds u₁) (hb₂ : ¬ m₂.BadHolds u₂) : ¬ top.BadHolds v := by
  intro hbad
  obtain ⟨w, vs, hr, rfl, rfl, rfl, _, hw⟩ := view_realize o (fun _ => false) hv hi hc h₁ h₂
  refine hu w ?_
  rw [liftObl, cnfSat_append, cnfSat_append, cnfSat_append, noBadCnf_sat hr o.s₁.fits,
    noBadCnf_sat hr o.s₂.fits, cnfSat_cons,
    someClause_sat hr fun _ hl => fits_used o.enc.fa (top.bad_used hl)]
  exact ⟨hw, hb₁, hb₂, hbad, cnfSat_nil w⟩

theorem resetObl_sound {N : Nat} {top sub : Aiger} {m : PortMap} (ht : Fits N top)
    (hu : Unsat (resetObl N top sub m)) (s : top.State) (hs : top.InitState s) :
    sub.InitState (m.proj top sub s) := by
  intro k b hb
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨v, hv, rfl, _⟩ := Aiger.wf_exists ht.1 s (fun _ => false)
  refine (unsat_iff_not_exists _).mp hu ((exists_sat_iff (Nat.zero_lt_of_lt ht.2)
    (P := fun vs => top.Consistent (vs 0) ∧ top.InitState (top.stateOf (vs 0)) ∧
      ∃ (k : Fin sub.numLatches) (b : Bool), sub.latchInit k = some b ∧
        litVal (vs 0) (PortMap.flip (m.curLit top k) b) = true) ?_).mpr
    ⟨fun _ => v, hv, hs, k, b, hb, ?_⟩)
  · intro w vs hr
    rw [resetObl, cnfSat_append, cnfSat_append, consCnf_sat hr ht, initCnf_sat hr ht, cnfSat_cons]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have e : ∀ k b, litVal w (sh N 0 (PortMap.flip (m.curLit top k) b)) =
        litVal (vs 0) (PortMap.flip (m.curLit top k) b) := fun k b =>
      litVal_sh hr (by rw [flip_div]; exact curLit_fits ht m k)
    simp only [ClauseSat, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, cnfSat_nil,
      and_true]
    constructor
    · rintro ⟨_, ⟨k, hk, b, hb, rfl⟩, hl⟩; exact ⟨⟨k, hk⟩, b, hb, by rwa [e] at hl⟩
    · rintro ⟨k, b, hb, hl⟩; exact ⟨_, ⟨k, k.isLt, b, hb, rfl⟩, by rwa [e]⟩
  · rw [PortMap.litVal_flip, PortMap.curLit_val sub m hv.1]
    revert hne
    cases m.proj top sub (top.stateOf v) k <;> cases b <;> simp

/-! ## Certificates -/

/-- A safety certificate for one circuit. -/
inductive SafetyCert where
  | ind (inv : Aiger) (pfInit pfStep pfSafe : UnsatProof)
  | kind (inv : Aiger) (pfInit pfStep : UnsatProof) (pfBase : List UnsatProof) (pfKStep : UnsatProof)
deriving Inhabited

/-- Check a safety certificate, assuming only the constraints selected by `now` in the last step. -/
def checkSafetyCertIf (now : Nat → Bool) (a : Aiger) : SafetyCert → Bool
  | .ind inv i s p => checkIndCert now a inv i s p
  | .kind inv i s b p => checkKCert now a inv i s b p

theorem checkSafetyCertIf_sound {now : Nat → Bool} {a : Aiger} {c : SafetyCert}
    (h : checkSafetyCertIf now a c = true) : (a.sysIf now).Safe := by
  cases c with
  | ind => exact checkIndCert_sound h
  | kind => exact checkKCert_sound h

/-- Check a safety certificate. -/
def checkSafetyCert (strict : Bool) : Aiger → SafetyCert → Bool := checkSafetyCertIf (Aiger.sel strict)

theorem checkSafetyCert_sound {strict : Bool} {a : Aiger} {c : SafetyCert}
    (h : checkSafetyCert strict a c = true) : (a.sys strict).Safe :=
  a.safe_of_sel <| checkSafetyCertIf_sound h

/-- The circuit with no inputs, latches, gates or properties. -/
def emptyAiger : Aiger where
  maxVar := 0
  inputs := #[]
  latches := #[]
  outputs := #[]
  ands := #[]

/-- The port map of `emptyAiger`. -/
def emptyMap : PortMap := ⟨#[], #[]⟩

/-- Block size for a compositional certificate. -/
def viewSize (top inv m₁ m₂ : Aiger) : Nat :=
  max (max (max top.maxVar inv.maxVar) (max m₁.maxVar m₂.maxVar))
    (max m₁.numLatches m₂.numLatches) + 1

/-- Structural preconditions of a compositional certificate. -/
def viewOkB (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : Bool :=
  certOk top inv && m₁.wf && m₂.wf && p₁.ok top m₁ && p₂.ok top m₂

theorem viewOkB_spec {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (h : viewOkB top inv m₁ m₂ p₁ p₂ = true) :
    ViewOk (viewSize top inv m₁ m₂) top inv m₁ m₂ p₁ p₂ := by
  simp only [viewOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e := certOk_enc hc
  refine ⟨⟨⟨e.fa.1, ?_⟩, ⟨e.fi.1, ?_⟩, e.inv⟩, ⟨⟨h1, ?_⟩, ?_, h3⟩, ⟨⟨h2, ?_⟩, ?_, h4⟩⟩ <;>
    (unfold viewSize; omega)

/-- Hierarchical certificate: the top invariant, the reset / simulation / lifting refutations and
a safety certificate of the submodule under its own assumptions. -/
structure HierCert where
  inv : Aiger
  pfInit : UnsatProof
  pfStep : UnsatProof
  sub : Aiger
  map : PortMap
  pfReset : UnsatProof
  pfSim : UnsatProof
  pfLift : UnsatProof
  subCert : SafetyCert
deriving Inhabited

/-- **Hierarchical assume-guarantee certificate checker.** -/
def checkAigerHierCert (top : Aiger) (c : HierCert) : Bool :=
  let N := viewSize top c.inv c.sub emptyAiger
  viewOkB top c.inv c.sub emptyAiger c.map emptyMap &&
  checkInvariant N top c.inv c.pfInit c.pfStep &&
  checkUnsat (resetObl N top c.sub c.map) c.pfReset &&
  checkUnsat (simObl N top c.inv c.sub emptyAiger c.map emptyMap) c.pfSim &&
  checkUnsat (liftObl N top c.inv c.sub emptyAiger c.map emptyMap) c.pfLift &&
  checkSafetyCert false c.sub c.subCert

theorem empty_not_bad (u : Valuation) : ¬ emptyAiger.BadHolds u := by
  rintro ⟨l, hl, _⟩; simp [emptyAiger, Aiger.badLits] at hl

/-- **End-to-end soundness of hierarchical certificates**, via Wave 1's
`veval_local_proof_lifting_sound`. -/
theorem checkAigerHierCert_sound {top : Aiger} {c : HierCert}
    (h : checkAigerHierCert top c = true) : top.toTransSys.Safe := by
  simp only [checkAigerHierCert, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ho, hI⟩, hreset⟩, hsim⟩, hlift⟩, hsub⟩ := h
  have o := viewOkB_spec ho
  have halways := checkInvariant_always o.enc hI
  have hsafe := checkSafetyCert_sound hsub
  have hsimU := checkUnsat_sound hsim
  have hE : emptyAiger.wf = true := o.s₂.fits.1
  -- The submodule's assumptions are discharged in every invariant state of the top circuit.
  have hsim' : ∀ {v u : Valuation}, top.Consistent v → InvHolds top c.inv (top.stateOf v) →
      top.ConstraintsHold v → c.map.Drives top c.sub v u →
      c.sub.ConstraintsHold u ∧ c.map.proj top c.sub (top.nextOf v) = c.sub.nextOf u := by
    intro v u hv hi hc hd
    obtain ⟨u₂, hd₂⟩ := PortMap.drives_exists (top := top) emptyMap hE v
    exact simObl_sound o hsimU hv hi hc hd hd₂ (empty_not_bad u₂)
  -- `top` with its property relativized to the discharged assumption
  let top' : TransSys := { top.toTransSys with
    Property := fun s => InvHolds top c.inv s → top.NoBad false s }
  have hreach : ∀ s, top.toTransSys.Reach s → top'.Reach s := by
    intro s hs
    induction hs with
    | init hi => exact .init hi
    | step _ ht ih => exact .step ih ht
  have hreach' : ∀ s, top'.Reach s → top.toTransSys.Reach s := by
    intro s hs
    induction hs with
    | init hi => exact .init hi
    | step _ ht ih => exact .step ih ht
  have hmain := TransSys.veval_local_proof_lifting_sound (top := top') (sub := c.sub.toTransSys)
    (π := c.map.proj top c.sub) (A := InvHolds top c.inv) (A_local := fun _ => True)
    (P_local := c.sub.toTransSys.Property)
    ⟨fun s hs _ => resetObl_sound o.enc.fa (checkUnsat_sound hreset) s hs, ?_⟩
    (fun _ _ => trivial) (fun s hs => halways s (hreach' s hs)) (fun u hu _ => hsafe u hu) ?_
  · exact fun s hs => hmain s (hreach s hs) (halways s hs)
  · rintro s s' ⟨v, hv, rfl, hc, rfl⟩ hi _
    obtain ⟨u, hd⟩ := PortMap.drives_exists (top := top) c.map o.s₁.fits.1 v
    obtain ⟨h1, h2⟩ := hsim' hv hi hc hd
    exact ⟨u, hd.cons, hd.state, h1, h2⟩
  · intro s hp hi v hv hst hc
    subst hst
    obtain ⟨u, hd⟩ := PortMap.drives_exists (top := top) c.map o.s₁.fits.1 v
    obtain ⟨u₂, hd₂⟩ := PortMap.drives_exists (top := top) emptyMap hE v
    have hk := (hsim' hv hi (hc rfl) hd).1
    exact liftObl_sound o (checkUnsat_sound hlift) hv hi (hc rfl) hd hd₂
      (hp u hd.cons hd.state (fun _ => hk)) (empty_not_bad u₂)

/-- Circular certificate: two submodules, each of which may assume the other's guarantee in the
current step to justify its own next step.  Guarantees are *strict*: they must hold for all
inputs in every reachable state, because the partner's assumption is not available in the same
step.  This is what breaks the circularity. -/
structure CircCert where
  inv : Aiger
  pfInit : UnsatProof
  pfStep : UnsatProof
  m₁ : Aiger
  map₁ : PortMap
  m₂ : Aiger
  map₂ : PortMap
  pfReset₁ : UnsatProof
  pfReset₂ : UnsatProof
  pfSim₁ : UnsatProof
  pfSim₂ : UnsatProof
  pfLift : UnsatProof
  cert₁ : SafetyCert
  cert₂ : SafetyCert
deriving Inhabited

/-- **Circular assume-guarantee certificate checker.** -/
def checkAigerCircCert (top : Aiger) (c : CircCert) : Bool :=
  let N := viewSize top c.inv c.m₁ c.m₂
  viewOkB top c.inv c.m₁ c.m₂ c.map₁ c.map₂ &&
  checkInvariant N top c.inv c.pfInit c.pfStep &&
  checkUnsat (resetObl N top c.m₁ c.map₁) c.pfReset₁ &&
  checkUnsat (resetObl N top c.m₂ c.map₂) c.pfReset₂ &&
  checkUnsat (simObl N top c.inv c.m₁ c.m₂ c.map₁ c.map₂) c.pfSim₁ &&
  checkUnsat (simObl N top c.inv c.m₂ c.m₁ c.map₂ c.map₁) c.pfSim₂ &&
  checkUnsat (liftObl N top c.inv c.m₁ c.m₂ c.map₁ c.map₂) c.pfLift &&
  checkSafetyCert true c.m₁ c.cert₁ &&
  checkSafetyCert true c.m₂ c.cert₂

/-- One half of the circular argument: along a top trace on which the partner's guarantee held at
all earlier steps, the submodule's guarantee holds now. -/
theorem circ_half {N : Nat} {top inv m₁ m₂ : Aiger} {p₁ p₂ : PortMap}
    (o : ViewOk N top inv m₁ m₂ p₁ p₂)
    (halways : ∀ s, top.toTransSys.Reach s → InvHolds top inv s)
    (hreset : Unsat (resetObl N top m₁ p₁)) (hsim : Unsat (simObl N top inv m₁ m₂ p₁ p₂))
    (hsafe : m₁.toStrictTransSys.Safe) (k : Nat) (tr : top.toTransSys.Trace k)
    (hb : TransSys.HoldsBefore tr (fun s => m₂.NoBad true (p₂.proj top m₂ s))) :
    m₁.NoBad true (p₁.proj top m₁ tr.last) := by
  have hs : TransSys.SimulatesOnSource top.toTransSys m₁.toStrictTransSys (p₁.proj top m₁)
      (fun s => m₂.NoBad true (p₂.proj top m₂ s) ∧ InvHolds top inv s) := by
    refine ⟨fun s hi => resetObl_sound o.enc.fa hreset s hi, ?_⟩
    rintro s s' ⟨v, hv, rfl, hc, rfl⟩ ⟨hg, hi⟩
    obtain ⟨u₁, hd₁⟩ := PortMap.drives_exists (top := top) p₁ o.s₁.fits.1 v
    obtain ⟨u₂, hd₂⟩ := PortMap.drives_exists (top := top) p₂ o.s₂.fits.1 v
    obtain ⟨h1, h2⟩ := simObl_sound o hsim hv hi hc hd₁ hd₂
      (hg u₂ hd₂.cons hd₂.state (fun hf => by cases hf))
    exact ⟨u₁, hd₁.cons, hd₁.state, h1, h2⟩
  have := (TransSys.traceProjectOnSource hs tr
    (fun i => ⟨hb i, halways _ (tr.reach_at i.castSucc)⟩)).reach_last
  exact hsafe _ this

/-- **End-to-end soundness of circular certificates**, via Wave 1's
`mcmillan_circular_ag_sound`. -/
theorem checkAigerCircCert_sound {top : Aiger} {c : CircCert}
    (h : checkAigerCircCert top c = true) : top.toTransSys.Safe := by
  simp only [checkAigerCircCert, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ho, hI⟩, hr₁⟩, hr₂⟩, hs₁⟩, hs₂⟩, hlift⟩, hc₁⟩, hc₂⟩ := h
  have o := viewOkB_spec ho
  have halways := checkInvariant_always o.enc hI
  have hag := TransSys.mcmillan_circular_ag_sound (sys := top.toTransSys)
    (A₁ := fun s => c.m₁.NoBad true (c.map₁.proj top c.m₁ s))
    (A₂ := fun s => c.m₂.NoBad true (c.map₂.proj top c.m₂ s))
    (circ_half o halways (checkUnsat_sound hr₁) (checkUnsat_sound hs₁) (checkSafetyCert_sound hc₁))
    (circ_half o.symm halways (checkUnsat_sound hr₂) (checkUnsat_sound hs₂)
      (checkSafetyCert_sound hc₂))
  intro s hs v hv hst hc
  subst hst
  obtain ⟨u₁, hd₁⟩ := PortMap.drives_exists (top := top) c.map₁ o.s₁.fits.1 v
  obtain ⟨u₂, hd₂⟩ := PortMap.drives_exists (top := top) c.map₂ o.s₂.fits.1 v
  exact liftObl_sound o (checkUnsat_sound hlift) hv (halways _ hs) (hc rfl) hd₁ hd₂
    (hag.1 _ hs u₁ hd₁.cons hd₁.state (fun hf => by cases hf))
    (hag.2 _ hs u₂ hd₂.cons hd₂.state (fun hf => by cases hf))

end VmcCheck
