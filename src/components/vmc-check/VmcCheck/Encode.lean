import VmcCheck.Wf

/-!
# CNF encoding of circuits and execution paths

A CNF variable space is split into blocks of `N` variables; block `t` holds one copy of a
circuit.  Every AND gate is translated by its three Tseitin clauses.  All lemmas are
equivalences, so the encoding is proved equisatisfiable, not only sound.
-/

namespace VmcCheck

open VmcProto

/-- Literal `l` of block `t`. -/
def sh (N t l : Nat) : Nat := l + 2 * (N * t)

/-- `vs t` is the part of `w` stored in block `t`. -/
def Rel (N : Nat) (w : Valuation) (vs : Nat → Valuation) : Prop :=
  ∀ t x, x < N → w (x + N * t) = vs t x

theorem litVal_sh {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs) {t l : Nat}
    (hl : l / 2 < N) : litVal w (sh N t l) = litVal (vs t) l := by
  have h1 : (l + 2 * (N * t)) / 2 = l / 2 + N * t := by omega
  have h2 : (l + 2 * (N * t)) % 2 = l % 2 := by omega
  simp only [litVal, sh, h1, h2, h t _ hl]

/-- A CNF whose satisfaction depends only on the blocks is satisfiable iff some family of block
valuations meets its meaning `P`. -/
theorem exists_sat_iff {N : Nat} (hN : 0 < N) {f : Cnf} {P : (Nat → Valuation) → Prop}
    (h : ∀ w vs, Rel N w vs → (CnfSat w f ↔ P vs)) : (∃ w, CnfSat w f) ↔ ∃ vs, P vs := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨fun t x => w (x + N * t), (h w _ (fun _ _ _ => rfl)).mp hw⟩
  · rintro ⟨vs, hv⟩
    refine ⟨fun x => vs (x / N) (x % N), (h _ vs ?_).mpr hv⟩
    intro t x hx
    show vs ((x + N * t) / N) ((x + N * t) % N) = vs t x
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]

theorem unsat_iff_not_exists (f : Cnf) : Unsat f ↔ ¬ ∃ w, CnfSat w f := by simp [Unsat]

/-! ## Building blocks -/

/-- Tseitin clauses of one gate in block `t`. -/
def gateCnf (N t : Nat) (g : AndGate) : Cnf :=
  let o := sh N t (2 * g.var)
  let x := sh N t g.rhs0
  let y := sh N t g.rhs1
  [[neg o, x], [neg o, y], [o, neg x, neg y]]

/-- The combinational part of circuit `a` in block `t`. -/
def consCnf (N t : Nat) (a : Aiger) : Cnf :=
  [neg (sh N t 0)] :: a.ands.toList.flatMap (gateCnf N t)

/-- All literals of `ls` hold in block `t`. -/
def unitsCnf (N t : Nat) (ls : List Nat) : Cnf := ls.map fun l => [sh N t l]

/-- All literals of `ls` are false in block `t`. -/
def noneCnf (N t : Nat) (ls : List Nat) : Cnf := ls.map fun l => [neg (sh N t l)]

/-- Two global literals are equal. -/
def eqCnf (x y : Nat) : Cnf := [[neg x, y], [x, neg y]]

/-- Every literal of `a` that the encoding uses fits in a block. -/
def Fits (N : Nat) (a : Aiger) : Prop := a.wf = true ∧ a.maxVar < N

section
variable {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
include h

theorem gateCnf_sat {t : Nat} {g : AndGate} (h0 : g.var < N) (h1 : g.rhs0 / 2 < N)
    (h2 : g.rhs1 / 2 < N) : CnfSat w (gateCnf N t g) ↔ GateOk (vs t) g := by
  have ho : litVal w (sh N t (2 * g.var)) = vs t g.var := by
    rw [litVal_sh h (by omega), litVal_pos]
  simp only [gateCnf, cnfSat_cons, cnfSat_nil, clauseSat_cons, clauseSat_nil, litVal_neg, ho,
    litVal_sh h h1, litVal_sh h h2, GateOk]
  cases vs t g.var <;> cases litVal (vs t) g.rhs0 <;> cases litVal (vs t) g.rhs1 <;> simp

theorem consCnf_sat {t : Nat} {a : Aiger} (ha : Fits N a) :
    CnfSat w (consCnf N t a) ↔ a.Consistent (vs t) := by
  have hr := (Aiger.wf_range ha.1).1
  have hN := ha.2
  have h0 : litVal w (sh N t 0) = vs t 0 := by rw [litVal_sh h (by omega)]; simp [litVal]
  simp only [consCnf, cnfSat_cons, clauseSat_cons, clauseSat_nil, litVal_neg, h0, or_false,
    Bool.not_eq_true', cnfSat_flatMap, Aiger.Consistent, Array.mem_toList_iff]
  refine and_congr_right fun _ => forall_congr' fun g => forall_congr' fun hg => ?_
  obtain ⟨h1, h2, h3⟩ := hr g hg
  exact gateCnf_sat h (by omega) (by omega) (by omega)

theorem unitsCnf_sat {t : Nat} {ls : List Nat} (hl : ∀ l ∈ ls, l / 2 < N) :
    CnfSat w (unitsCnf N t ls) ↔ ∀ l ∈ ls, litVal (vs t) l = true := by
  simp only [unitsCnf, CnfSat, List.forall_mem_map, clauseSat_cons, clauseSat_nil, or_false]
  exact forall_congr' fun l => forall_congr' fun hm => by rw [litVal_sh h (hl l hm)]

theorem noneCnf_sat {t : Nat} {ls : List Nat} (hl : ∀ l ∈ ls, l / 2 < N) :
    CnfSat w (noneCnf N t ls) ↔ ¬ ∃ l ∈ ls, litVal (vs t) l = true := by
  simp only [noneCnf, CnfSat, List.forall_mem_map, clauseSat_cons, clauseSat_nil, or_false,
    litVal_neg, Bool.not_eq_true', not_exists, not_and, Bool.not_eq_true]
  exact forall_congr' fun l => forall_congr' fun hm => by rw [litVal_sh h (hl l hm)]

theorem someClause_sat {t : Nat} {ls : List Nat} (hl : ∀ l ∈ ls, l / 2 < N) :
    ClauseSat w (ls.map (sh N t)) ↔ ∃ l ∈ ls, litVal (vs t) l = true := by
  simp only [ClauseSat, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hm, rfl⟩, hv⟩; exact ⟨l, hm, by rwa [litVal_sh h (hl l hm)] at hv⟩
  · rintro ⟨l, hm, hv⟩; exact ⟨_, ⟨l, hm, rfl⟩, by rwa [litVal_sh h (hl l hm)]⟩

theorem someFalse_sat {t : Nat} {ls : List Nat} (hl : ∀ l ∈ ls, l / 2 < N) :
    ClauseSat w (ls.map fun l => neg (sh N t l)) ↔ ¬ ∀ l ∈ ls, litVal (vs t) l = true := by
  simp only [ClauseSat, List.mem_map, Classical.not_forall, Bool.not_eq_true]
  constructor
  · rintro ⟨_, ⟨l, hm, rfl⟩, hv⟩
    exact ⟨l, hm, by rwa [litVal_neg, litVal_sh h (hl l hm), Bool.not_eq_true'] at hv⟩
  · rintro ⟨l, hm, hv⟩
    exact ⟨_, ⟨l, hm, rfl⟩, by rwa [litVal_neg, litVal_sh h (hl l hm), Bool.not_eq_true']⟩

omit h in
theorem eqCnf_sat {x y : Nat} : CnfSat w (eqCnf x y) ↔ litVal w x = litVal w y := by
  simp only [eqCnf, cnfSat_cons, cnfSat_nil, clauseSat_cons, clauseSat_nil, litVal_neg]
  cases litVal w x <;> cases litVal w y <;> simp

end

/-! ## Invariant circuits -/

/-- An invariant candidate is a combinational circuit over the latches of `a`: its `j`-th input
is the `j`-th latch and the invariant holds when all outputs are true. -/
def invOk (a inv : Aiger) : Bool :=
  inv.wf && inv.numInputs == a.numLatches && inv.numLatches == 0

/-- The state predicate denoted by an invariant circuit. -/
def InvHolds (a inv : Aiger) (s : a.State) : Prop :=
  ∀ u, inv.Consistent u → (∀ j : Fin a.numLatches, u (inv.inputVar j) = s j) →
    ∀ o ∈ inv.outputs, litVal u o = true

theorem inv_exists {a inv : Aiger} (h : invOk a inv = true) (s : a.State) :
    ∃ u, inv.Consistent u ∧ ∀ j : Fin a.numLatches, u (inv.inputVar j) = s j := by
  simp only [invOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨u, hu, _, hi⟩ :=
    Aiger.wf_exists h.1.1 (fun _ => false) (fun j => s ⟨j, by have := j.isLt; omega⟩)
  exact ⟨u, hu, fun j => congrFun hi ⟨j, by have := j.isLt; omega⟩⟩

/-- One consistent valuation decides `InvHolds`. -/
theorem invHolds_iff {a inv : Aiger} (h : invOk a inv = true) {s : a.State} {u : Valuation}
    (hu : inv.Consistent u) (hs : ∀ j : Fin a.numLatches, u (inv.inputVar j) = s j) :
    InvHolds a inv s ↔ ∀ o ∈ inv.outputs, litVal u o = true := by
  simp only [invOk, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun hi => hi u hu hs, fun ho u' hu' hs' o hm => ?_⟩
  rw [Aiger.wf_unique h.1.1 hu' hu ?_ ?_ o (inv.output_used hm)]
  · exact ho o hm
  · funext j; exact absurd j.isLt (by omega)
  · funext j
    have hj : j.val < a.numLatches := by have := j.isLt; omega
    exact (hs' ⟨j, hj⟩).trans (hs ⟨j, hj⟩).symm

/-! ## Paths

Frame `t` uses block `2 * t` for the circuit and block `2 * t + 1` for the invariant circuit. -/

/-- Invariant inputs in frame `t` equal the latches in frame `t`. -/
def linkInvCnf (N bc bi : Nat) (a inv : Aiger) : Cnf :=
  (List.range a.numLatches).flatMap fun j =>
    eqCnf (sh N bi (2 * inv.inputVar j)) (sh N bc (2 * a.latchVar j))

/-- One time frame. -/
def frameCnf (N : Nat) (a inv : Aiger) (t : Nat) : Cnf :=
  consCnf N (2 * t) a ++ consCnf N (2 * t + 1) inv ++ linkInvCnf N (2 * t) (2 * t + 1) a inv

/-- One clock step from frame `t` to frame `t + 1`. -/
def transCnf (N : Nat) (a : Aiger) (t : Nat) : Cnf :=
  unitsCnf N (2 * t) a.constraints.toList ++
  (List.range a.numLatches).flatMap fun j =>
    eqCnf (sh N (2 * (t + 1)) (2 * a.latchVar j)) (sh N (2 * t) (a.latchNext j))

/-- A path with `m` steps. -/
def pathCnf (N : Nat) (a inv : Aiger) (m : Nat) : Cnf :=
  (List.range (m + 1)).flatMap (frameCnf N a inv) ++ (List.range m).flatMap (transCnf N a)

/-- Reset literals of the initialized latches. -/
def initLits (a : Aiger) : List Nat :=
  (List.range a.numLatches).filterMap fun j =>
    (a.latchInit j).map fun b => if b then 2 * a.latchVar j else neg (2 * a.latchVar j)

/-- Meaning of `pathCnf`: `V t` and `U t` are the circuit and invariant valuations of frame `t`. -/
structure PathSem (a inv : Aiger) (m : Nat) (V U : Nat → Valuation) : Prop where
  cons : ∀ t ≤ m, a.Consistent (V t)
  icons : ∀ t ≤ m, inv.Consistent (U t)
  link : ∀ t ≤ m, ∀ j : Fin a.numLatches, U t (inv.inputVar j) = a.stateOf (V t) j
  constr : ∀ t < m, a.ConstraintsHold (V t)
  step : ∀ t < m, a.stateOf (V (t + 1)) = a.nextOf (V t)

/-- The path encoding is applicable to `a` and `inv`. -/
structure EncOk (N : Nat) (a inv : Aiger) : Prop where
  fa : Fits N a
  fi : Fits N inv
  inv : invOk a inv = true

theorem linkInvCnf_sat {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
    {a inv : Aiger} (e : EncOk N a inv) (bc bi : Nat) :
    CnfSat w (linkInvCnf N bc bi a inv) ↔
      ∀ j : Fin a.numLatches, vs bi (inv.inputVar j) = a.stateOf (vs bc) j := by
  have ha := e.fa.2; have hi := e.fi.2
  have he := e.inv
  simp only [invOk, Bool.and_eq_true, beq_iff_eq] at he
  simp only [linkInvCnf, cnfSat_flatMap, List.mem_range, eqCnf_sat]
  refine ⟨fun H j => ?_, fun H j hj => ?_⟩
  · have h1 := (Aiger.wf_range e.fi.1).2.2.1 j (by have := j.isLt; omega)
    have h2 := (Aiger.wf_range e.fa.1).2.2.2 j j.isLt
    have := H j j.isLt
    rwa [litVal_sh h (by omega), litVal_sh h (by omega), litVal_pos, litVal_pos] at this
  · have h1 := (Aiger.wf_range e.fi.1).2.2.1 j (by omega)
    have h2 := (Aiger.wf_range e.fa.1).2.2.2 j hj
    rw [litVal_sh h (by omega), litVal_sh h (by omega), litVal_pos, litVal_pos]
    exact H ⟨j, hj⟩

theorem fits_used {N : Nat} {a : Aiger} (h : Fits N a) {l : Nat} (hl : l ∈ a.usedLits) :
    l / 2 < N := Nat.lt_of_le_of_lt ((Aiger.wf_range h.1).2.1 l hl) h.2

theorem fits_latch {N : Nat} {a : Aiger} (h : Fits N a) {j : Nat} (hj : j < a.numLatches) :
    2 * a.latchVar j / 2 < N := by
  have := (Aiger.wf_range h.1).2.2.2 j hj; have := h.2; omega

theorem constraintsCnf_sat {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
    {a : Aiger} (ha : Fits N a) (b : Nat) :
    CnfSat w (unitsCnf N b a.constraints.toList) ↔ a.ConstraintsHold (vs b) := by
  rw [unitsCnf_sat h fun l hl => fits_used ha (a.constraint_used (Array.mem_toList_iff.mp hl))]
  simp [Aiger.ConstraintsHold]

theorem transCnf_sat {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
    {a : Aiger} (ha : Fits N a) (t : Nat) :
    CnfSat w (transCnf N a t) ↔ a.ConstraintsHold (vs (2 * t)) ∧
      a.stateOf (vs (2 * (t + 1))) = a.nextOf (vs (2 * t)) := by
  simp only [transCnf, cnfSat_append, constraintsCnf_sat h ha, cnfSat_flatMap, List.mem_range,
    eqCnf_sat]
  refine and_congr_right fun _ => ⟨fun H => funext fun j => ?_, fun H j hj => ?_⟩
  · have := H j j.isLt
    rwa [litVal_sh h (fits_latch ha j.isLt), litVal_sh h (fits_used ha (a.latchNext_used j.isLt)),
      litVal_pos] at this
  · rw [litVal_sh h (fits_latch ha hj), litVal_sh h (fits_used ha (a.latchNext_used hj)),
      litVal_pos]
    exact congrFun H ⟨j, hj⟩

/-- **The path encoding is exact.** -/
theorem pathCnf_sat {N : Nat} {w : Valuation} {vs : Nat → Valuation} (h : Rel N w vs)
    {a inv : Aiger} (e : EncOk N a inv) (m : Nat) :
    CnfSat w (pathCnf N a inv m) ↔
      PathSem a inv m (fun t => vs (2 * t)) (fun t => vs (2 * t + 1)) := by
  simp only [pathCnf, frameCnf, cnfSat_append, cnfSat_flatMap, List.mem_range, consCnf_sat h e.fa,
    consCnf_sat h e.fi, linkInvCnf_sat h e, transCnf_sat h e.fa]
  constructor
  · rintro ⟨hf, ht⟩
    exact ⟨fun t hm => (hf t (by omega)).1.1, fun t hm => (hf t (by omega)).1.2,
      fun t hm => (hf t (by omega)).2, fun t hm => (ht t hm).1, fun t hm => (ht t hm).2⟩
  · intro p
    exact ⟨fun t hm => ⟨⟨p.cons t (by omega), p.icons t (by omega)⟩, p.link t (by omega)⟩,
      fun t hm => ⟨p.constr t hm, p.step t hm⟩⟩

theorem initLits_sat {a : Aiger} (v : Valuation) :
    (∀ l ∈ initLits a, litVal v l = true) ↔ a.InitState (a.stateOf v) := by
  simp only [initLits, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · intro H j b hb
    have := H _ ⟨j, j.isLt, b, hb, rfl⟩
    cases b <;> simpa [Aiger.stateOf] using this
  · rintro H _ ⟨j, hj, b, hb, rfl⟩
    have := H ⟨j, hj⟩ b hb
    cases b <;> simpa [Aiger.stateOf] using this

theorem initLits_fits {N : Nat} {a : Aiger} (h : Fits N a) : ∀ l ∈ initLits a, l / 2 < N := by
  simp only [initLits, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  rintro _ ⟨j, hj, b, _, rfl⟩
  have := fits_latch h hj
  cases b
  · simpa [neg_div] using this
  · simpa using this

end VmcCheck
