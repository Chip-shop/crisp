import VmcCheck.Aiger

/-!
# Well-formed circuits, and why their semantics is functional

`Aiger.wf` checks that sources (constant, inputs, latches) are distinct, that the AND gates can be
ordered so that every gate only reads defined variables and defines a new one, that every used
literal is defined, and that all literals respect `maxVar`.  The gate order comes from an
untrusted search, so gates may appear in any order in the file.

* `wf_exists`: every state/input pair extends to a consistent valuation.
* `wf_unique`: that extension is unique on all used literals.
* `step_iff_functional`: hence the relational semantics is the usual functional one.
-/

namespace VmcCheck

open VmcProto

/-- A gate equation. -/
def GateOk (v : Valuation) (g : AndGate) : Prop :=
  v g.var = (litVal v g.rhs0 && litVal v g.rhs1)

/-- Update a valuation at one variable. -/
def update (v : Valuation) (x : Nat) (b : Bool) : Valuation := fun y => if y = x then b else v y

/-- Check gates in evaluation order, tracking the defined variables. -/
def topoRun : Array Bool → List AndGate → Option (Array Bool)
  | d, [] => some d
  | d, g :: gs =>
    if d.getD (g.rhs0 / 2) false && d.getD (g.rhs1 / 2) false && !d.getD g.var true then
      topoRun (d.setIfInBounds g.var true) gs
    else none

/-- Variable `x` is marked as defined. -/
def Defd (d : Array Bool) (x : Nat) : Prop := d.getD x false = true

theorem defd_set {d : Array Bool} {x y : Nat} (hx : d.getD x true = false) :
    Defd (d.setIfInBounds x true) y ↔ y = x ∨ Defd d y := by
  have hlt : x < d.size := by
    refine Classical.byContradiction fun h => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hx
    cases hx
  simp only [Defd, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = y
  · subst h; simp [hlt]
  · simp only [h, ite_false]
    exact ⟨.inr, fun h' => h'.elim (fun e => absurd e.symm h) id⟩

theorem not_defd_of_getD_true {d : Array Bool} {x : Nat} (hx : d.getD x true = false) :
    ¬ Defd d x := by
  simp only [Defd, Array.getD_eq_getD_getElem?] at hx ⊢
  cases h : d[x]? <;> simp_all

theorem litVal_congr {v w : Valuation} {l : Nat} (h : v (l / 2) = w (l / 2)) :
    litVal v l = litVal w l := by simp [litVal, h]

theorem topo_mono : ∀ {gs : List AndGate} {d d' : Array Bool}, topoRun d gs = some d' →
    ∀ x, Defd d x → Defd d' x
  | [], _, _, h, _, hx => by cases h; exact hx
  | g :: gs, d, d', h, x, hx => by
    unfold topoRun at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact topo_mono h x ((defd_set hc.2).mpr (.inr hx))
    · cases h

theorem topo_exists : ∀ {gs : List AndGate} {d d' : Array Bool}, topoRun d gs = some d' →
    ∀ base : Valuation, ∃ v : Valuation, (∀ x, Defd d x → v x = base x) ∧ ∀ g ∈ gs, GateOk v g
  | [], _, _, _, base => ⟨base, fun _ _ => rfl, by simp⟩
  | g :: gs, d, d', h, base => by
    unfold topoRun at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨h0, h1⟩, hx⟩ := hc
      have hnd := not_defd_of_getD_true hx
      obtain ⟨v, hv, hg⟩ :=
        topo_exists h (update base g.var (litVal base g.rhs0 && litVal base g.rhs1))
      have hold : ∀ x, Defd d x → v x = base x := by
        intro x hdx
        rw [hv x ((defd_set hx).mpr (.inr hdx)), update, ite_eq_right]
        rintro rfl; exact hnd hdx
      refine ⟨v, hold, fun g' hg' => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · rw [GateOk, hv _ ((defd_set hx).mpr (.inl rfl)), update, ite_eq_left rfl,
          litVal_congr (hold _ h0), litVal_congr (hold _ h1)]
      · exact hg g' hg'
    · cases h

theorem topo_unique : ∀ {gs : List AndGate} {d d' : Array Bool}, topoRun d gs = some d' →
    ∀ {v w : Valuation}, (∀ x, Defd d x → v x = w x) → (∀ g ∈ gs, GateOk v g) →
      (∀ g ∈ gs, GateOk w g) → ∀ x, Defd d' x → v x = w x
  | [], _, _, h, _, _, hvw, _, _, x, hx => by cases h; exact hvw x hx
  | g :: gs, d, d', h, v, w, hvw, hv, hw, x, hx => by
    unfold topoRun at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨h0, h1⟩, hnx⟩ := hc
      refine topo_unique h ?_ (fun g' h' => hv g' (.tail _ h')) (fun g' h' => hw g' (.tail _ h')) x hx
      intro y hy
      rcases (defd_set hnx).mp hy with rfl | hy
      · rw [hv g (.head _), hw g (.head _), litVal_congr (hvw _ h0), litVal_congr (hvw _ h1)]
      · exact hvw y hy
    · cases h

namespace Aiger

/-- Untrusted: gate indices in an evaluation order, by depth-first search. -/
def topoOrder (a : Aiger) : Array Nat := Id.run do
  let n := a.ands.size
  let driver := (List.range n).foldl
    (fun (d : Array Nat) i => d.setIfInBounds (a.ands.getD i default).var i)
    (Array.replicate (a.maxVar + 1) n)
  -- `state`: 0 = new, 1 = opened, 2 = emitted
  let mut state : Array Nat := Array.replicate n 0
  let mut out : Array Nat := Array.mkEmpty n
  let mut stack : List Nat := []
  for root in [0:n] do
    if state.getD root 0 == 0 then
      stack := [root]
      -- every gate is opened and emitted at most once and pushes at most two children
      for _ in [0:4 * n + 4] do
        match stack with
        | [] => break
        | i :: rest =>
          if state.getD i 0 == 0 then
            state := state.setIfInBounds i 1
            let g := a.ands.getD i default
            for r in [g.rhs1, g.rhs0] do
              let k := driver.getD (r / 2) n
              if k < n && state.getD k 0 == 0 then stack := k :: stack
          else
            if state.getD i 0 == 1 then
              state := state.setIfInBounds i 2
              out := out.push i
            stack := rest
  return out

/-- The gates listed by `ord`. -/
def orderedGates (a : Aiger) (ord : Array Nat) : List AndGate :=
  ord.toList.map fun i => a.ands.getD i default

/-- Untrusted inverse of an index array. -/
def invert (n : Nat) (ord : Array Nat) : Array Nat :=
  ((List.range ord.size).foldl (fun (p : Array Nat) k => p.setIfInBounds (ord.getD k n) k)
    (Array.replicate n 0))

/-- Every gate occurs in the order `ord`. -/
def orderCovers (a : Aiger) (ord pos : Array Nat) : Bool :=
  (List.range a.ands.size).all fun i => ord.getD (pos.getD i 0) a.ands.size == i

/-- Untrusted: source index of each variable: input `j ↦ j`, latch `j ↦ I + j`, constant `↦ I + L`,
anything else `↦ I + L + 1`. -/
def sourceIndex (a : Aiger) : Array Nat :=
  let I := a.numInputs
  let L := a.numLatches
  let t := (Array.replicate (a.maxVar + 1) (I + L + 1)).setIfInBounds 0 (I + L)
  let t := (List.range I).foldl (fun (t : Array Nat) j => t.setIfInBounds (a.inputVar j) j) t
  (List.range L).foldl (fun (t : Array Nat) j => t.setIfInBounds (a.latchVar j) (I + j)) t

/-- The variable with source index `k`. -/
def sourceVar (a : Aiger) (k : Nat) : Nat :=
  if k < a.numInputs then a.inputVar k
  else if k - a.numInputs < a.numLatches then a.latchVar (k - a.numInputs) else 0

/-- The source index and `sourceVar` are mutually inverse, hence all sources differ and only
sources are marked. -/
def sourcesOk (a : Aiger) (idx : Array Nat) : Bool :=
  let I := a.numInputs
  let L := a.numLatches
  idx.getD 0 (I + L + 1) == I + L &&
  (List.range I).all (fun j => idx.getD (a.inputVar j) (I + L + 1) == j) &&
  (List.range L).all (fun j => idx.getD (a.latchVar j) (I + L + 1) == I + j) &&
  (List.range idx.size).all (fun x =>
    !decide (idx.getD x 0 ≤ I + L) || a.sourceVar (idx.getD x 0) == x)

/-- Every literal that is read by the environment. -/
def usedLits (a : Aiger) : List Nat :=
  a.latches.toList.map (·.next) ++ a.outputs.toList ++ a.bads.toList ++ a.constraints.toList ++
    a.justice.toList.flatMap (·.toList) ++ a.fairness.toList

/-- All variables are at most `maxVar`. -/
def inRange (a : Aiger) : Bool :=
  a.ands.all (fun g => decide (g.var ≤ a.maxVar) && decide (g.rhs0 / 2 ≤ a.maxVar) &&
    decide (g.rhs1 / 2 ≤ a.maxVar)) &&
  a.usedLits.all (fun l => decide (l / 2 ≤ a.maxVar)) &&
  (List.range a.numInputs).all (fun j => decide (a.inputVar j ≤ a.maxVar)) &&
  (List.range a.numLatches).all (fun j => decide (a.latchVar j ≤ a.maxVar))

/-- Well-formedness check. -/
def wf (a : Aiger) : Bool :=
  let ord := a.topoOrder
  let idx := a.sourceIndex
  a.inRange && a.sourcesOk idx && a.orderCovers ord (invert a.ands.size ord) &&
  match topoRun (idx.map (fun i => decide (i ≤ a.numInputs + a.numLatches))) (a.orderedGates ord) with
  | none => false
  | some d => a.usedLits.all fun l => d.getD (l / 2) false

/-- What `wf` guarantees, with the untrusted witnesses made explicit. -/
theorem wf_spec {a : Aiger} (h : a.wf = true) :
    a.inRange = true ∧ ∃ (idx ord pos : Array Nat) (d : Array Bool),
      a.sourcesOk idx = true ∧ a.orderCovers ord pos = true ∧
      topoRun (idx.map (fun i => decide (i ≤ a.numInputs + a.numLatches))) (a.orderedGates ord)
        = some d ∧ ∀ l ∈ a.usedLits, Defd d (l / 2) := by
  unfold wf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h4
  · cases h4
  · rename_i d hd
    exact ⟨h1, _, _, _, d, h2, h3, hd, List.all_eq_true.mp h4⟩

theorem mem_ordered {a : Aiger} {ord pos : Array Nat} (h : a.orderCovers ord pos = true)
    {g : AndGate} (hg : g ∈ a.ands) : g ∈ a.orderedGates ord := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [beq_iff_eq] at this
  have hlt : pos.getD i 0 < ord.size := by
    refine Classical.byContradiction fun hc => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at this
    simp at this; omega
  refine List.mem_map.mpr ⟨i, ?_, by simp [Array.getD_eq_getD_getElem?, hi]⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at this
  simp only [Option.getD_some] at this
  rw [← this]
  exact Array.getElem_mem_toList hlt

theorem ordered_mem {a : Aiger} {ord : Array Nat} {d d' : Array Bool}
    (hd : Defd d 0) (h : topoRun d (a.orderedGates ord) = some d')
    {g : AndGate} (hg : g ∈ a.orderedGates ord) : g ∈ a.ands := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  by_cases hi : i < a.ands.size
  · simp [Array.getD_eq_getD_getElem?, hi]
  · -- an out-of-range index yields the default gate, which redefines the constant
    exfalso
    have hdef : a.ands.getD i default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [hdef] at hg
    generalize a.orderedGates ord = gs at h hg
    induction gs generalizing d with
    | nil => cases hg
    | cons g gs ih =>
      unfold topoRun at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rcases List.mem_cons.mp hg with rfl | hg
        · exact not_defd_of_getD_true hc.2 hd
        · exact ih ((defd_set hc.2).mpr (.inr hd)) h hg
      · cases h

theorem getD_ne_default {t : Array Nat} {x d r : Nat} (h : t.getD x d = r) (hr : r ≠ d) :
    x < t.size := by
  refine Classical.byContradiction fun hc => ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h
  exact hr h.symm

theorem defd_source {t : Array Nat} {x d r k : Nat} (h : t.getD x d = r) (hx : x < t.size)
    (hr : r ≤ k) : Defd (t.map (fun i => decide (i ≤ k))) x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx, Option.getD_some] at h
  simp [Defd, Array.getD_eq_getD_getElem?, hx, h, hr]

/-- The three source checks, as facts about defined variables. -/
theorem sources_spec {a : Aiger} {idx : Array Nat} (h : a.sourcesOk idx = true) :
    let D := Defd (idx.map (fun i => decide (i ≤ a.numInputs + a.numLatches)))
    (idx.getD 0 0 = a.numInputs + a.numLatches ∧ D 0) ∧
    (∀ j < a.numInputs, idx.getD (a.inputVar j) 0 = j ∧ D (a.inputVar j)) ∧
    (∀ j < a.numLatches, idx.getD (a.latchVar j) 0 = a.numInputs + j ∧ D (a.latchVar j)) ∧
    (∀ x, D x → ∃ k, a.sourceVar k = x) := by
  simp only [sourcesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h0, hi⟩, hl⟩, hr⟩ := h
  have conv : ∀ x r, idx.getD x (a.numInputs + a.numLatches + 1) = r → x < idx.size →
      idx.getD x 0 = r := by
    intro x r hr hx
    simpa [Array.getD_eq_getD_getElem?, hx] using hr
  have hpos := getD_ne_default h0 (by omega)
  refine ⟨⟨conv _ _ h0 hpos, defd_source h0 hpos (Nat.le_refl _)⟩, fun j hj => ?_, fun j hj => ?_,
    fun x hx => ?_⟩
  · have hx := getD_ne_default (hi j hj) (by omega)
    exact ⟨conv _ _ (hi j hj) hx, defd_source (hi j hj) hx (by omega)⟩
  · have hx := getD_ne_default (hl j hj) (by omega)
    exact ⟨conv _ _ (hl j hj) hx, defd_source (hl j hj) hx (by omega)⟩
  · simp only [Defd, Array.getD_eq_getD_getElem?, Array.getElem?_map] at hx
    by_cases hlt : x < idx.size
    · simp only [Array.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hx
      have := hr x hlt
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some, hx,
        Bool.not_true, Bool.false_or, beq_iff_eq] at this
      exact ⟨_, this⟩
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hx

/-- **Existence**: in a well-formed circuit every state and input extend to a consistent
valuation. -/
theorem wf_exists {a : Aiger} (h : a.wf = true) (s : a.State) (i : a.Input) :
    ∃ v, a.Consistent v ∧ a.stateOf v = s ∧ a.inputOf v = i := by
  obtain ⟨_, idx, ord, pos, d, hsrc, hcov, hrun, _⟩ := wf_spec h
  obtain ⟨⟨h0, d0⟩, hi, hl, _⟩ := sources_spec hsrc
  let src : Nat → Bool := fun k =>
    if hk : k < a.numInputs then i ⟨k, hk⟩
    else if hk' : k - a.numInputs < a.numLatches then s ⟨k - a.numInputs, hk'⟩ else false
  obtain ⟨v, hv, hg⟩ := topo_exists hrun (fun x => src (idx.getD x 0))
  refine ⟨v, ⟨?_, fun g hg' => hg g (mem_ordered hcov hg')⟩, ?_, ?_⟩
  · rw [hv 0 d0, h0]; simp [src]; omega
  · funext j
    have := hl j j.isLt
    simp [stateOf, hv _ this.2, this.1, src]
    omega
  · funext j
    have := hi j j.isLt
    simp [inputOf, hv _ this.2, this.1, src]

/-- **Uniqueness**: in a well-formed circuit, state and input determine every used literal. -/
theorem wf_unique {a : Aiger} (h : a.wf = true) {v w : Valuation} (hv : a.Consistent v)
    (hw : a.Consistent w) (hs : a.stateOf v = a.stateOf w) (hi : a.inputOf v = a.inputOf w) :
    ∀ l ∈ a.usedLits, litVal v l = litVal w l := by
  obtain ⟨_, idx, ord, pos, d, hsrc, hcov, hrun, hused⟩ := wf_spec h
  obtain ⟨⟨_, d0⟩, _, _, honly⟩ := sources_spec hsrc
  have hgates := fun g hg => ordered_mem d0 hrun (g := g) hg
  intro l hl
  refine litVal_congr (topo_unique hrun ?_ (fun g hg => hv.2 g (hgates g hg))
    (fun g hg => hw.2 g (hgates g hg)) _ (hused l hl))
  -- both valuations agree on the sources
  intro x hx
  obtain ⟨k, rfl⟩ := honly x hx
  unfold sourceVar
  split
  · rename_i hk; exact congrFun hi ⟨k, hk⟩
  · split
    · rename_i _ hk; exact congrFun hs ⟨_, hk⟩
    · rw [hv.1, hw.1]

/-- Every literal respects `maxVar`; this is what the CNF block encoding needs. -/
theorem wf_range {a : Aiger} (h : a.wf = true) :
    (∀ g ∈ a.ands, g.var ≤ a.maxVar ∧ g.rhs0 / 2 ≤ a.maxVar ∧ g.rhs1 / 2 ≤ a.maxVar) ∧
    (∀ l ∈ a.usedLits, l / 2 ≤ a.maxVar) ∧
    (∀ j < a.numInputs, a.inputVar j ≤ a.maxVar) ∧
    (∀ j < a.numLatches, a.latchVar j ≤ a.maxVar) := by
  have h := (wf_spec h).1
  simp only [inRange, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun g hg => ⟨(h1 g hg).1.1, (h1 g hg).1.2, (h1 g hg).2⟩, h2, h3, h4⟩

theorem latchNext_used (a : Aiger) {j : Nat} (hj : j < a.numLatches) :
    a.latchNext j ∈ a.usedLits := by
  have : a.latchNext j ∈ a.latches.toList.map (·.next) := by
    refine List.mem_map.mpr ⟨a.latches[j], Array.getElem_mem_toList hj, ?_⟩
    simp [latchNext, Array.getD_eq_getD_getElem?, hj]
  simp [usedLits, List.append_assoc, this]

theorem output_used (a : Aiger) {l : Nat} (h : l ∈ a.outputs) : l ∈ a.usedLits := by
  simp [usedLits, h]

theorem bad_used (a : Aiger) {l : Nat} (h : l ∈ a.badLits) : l ∈ a.usedLits := by
  unfold badLits at h
  split at h <;> simp [usedLits, Array.mem_toList_iff.mp h]

theorem constraint_used (a : Aiger) {l : Nat} (h : l ∈ a.constraints) : l ∈ a.usedLits := by
  simp [usedLits, h]

/-! ## Functional reading -/

/-- The valuation determined by a state and an input (a specification-level function; the
executable simulator is `VmcCheck.Cex`). -/
noncomputable def eval (a : Aiger) (h : a.wf = true) (s : a.State) (i : a.Input) : Valuation :=
  (wf_exists h s i).choose

theorem eval_spec {a : Aiger} (h : a.wf = true) (s : a.State) (i : a.Input) :
    a.Consistent (a.eval h s i) ∧ a.stateOf (a.eval h s i) = s ∧ a.inputOf (a.eval h s i) = i :=
  (wf_exists h s i).choose_spec

/-- Every consistent valuation agrees with `eval` on the used literals. -/
theorem eval_eq {a : Aiger} (h : a.wf = true) {v : Valuation} (hv : a.Consistent v) :
    ∀ l ∈ a.usedLits, litVal v l = litVal (a.eval h (a.stateOf v) (a.inputOf v)) l :=
  have he := eval_spec h (a.stateOf v) (a.inputOf v)
  wf_unique h hv he.1 he.2.1.symm he.2.2.symm

/-- **Exactness of the transition relation**: `Step` is the graph of the next-state function,
restricted to inputs that satisfy the constraints. -/
theorem step_iff_functional {a : Aiger} (h : a.wf = true) (s s' : a.State) :
    a.Step s s' ↔ ∃ i, a.ConstraintsHold (a.eval h s i) ∧ s' = a.nextOf (a.eval h s i) := by
  constructor
  · rintro ⟨v, hv, rfl, hc, rfl⟩
    refine ⟨a.inputOf v, fun l hl => ?_, ?_⟩
    · rw [← eval_eq h hv l (a.constraint_used hl)]; exact hc l hl
    · funext j; exact eval_eq h hv _ (a.latchNext_used j.isLt)
  · rintro ⟨i, hc, rfl⟩
    have he := eval_spec h s i
    exact ⟨_, he.1, he.2.1, hc, rfl⟩

/-- **Exactness of the property**: the bad literals are false for every input that satisfies
the constraints. -/
theorem noBad_iff_functional {a : Aiger} (h : a.wf = true) (s : a.State) :
    a.NoBad false s ↔
      ∀ i, a.ConstraintsHold (a.eval h s i) → ¬ a.BadHolds (a.eval h s i) := by
  constructor
  · intro hb i hc
    have he := eval_spec h s i
    exact hb _ he.1 he.2.1 (fun _ => hc)
  · rintro hb v hv rfl hc ⟨l, hl, hlv⟩
    refine hb (a.inputOf v) (fun m hm => ?_) ⟨l, hl, ?_⟩
    · rw [← eval_eq h hv m (a.constraint_used hm)]; exact hc rfl m hm
    · rw [← eval_eq h hv l (a.bad_used hl)]; exact hlv

/-- A constraint-free circuit as a Wave 1 `CoreSVModule` (deterministic clocked module). -/
noncomputable def toCoreSV (a : Aiger) (h : a.wf = true) : CoreSVModule where
  State := a.State
  Input := a.Input
  init := a.InitState
  next s i := a.nextOf (a.eval h s i)
  prop s := ∀ i, ¬ a.BadHolds (a.eval h s i)

/-- For constraint-free circuits the AIGER semantics and the Wave 1 `CoreSVModule` semantics
have the same safety. -/
theorem safe_iff_coreSV {a : Aiger} (h : a.wf = true) (hc : a.constraints = #[]) :
    a.toTransSys.Safe ↔ (a.toCoreSV h).toTransSys.Safe := by
  have hcon : ∀ v, a.ConstraintsHold v := by simp [ConstraintsHold, hc]
  have hstep : ∀ s s', a.toTransSys.Trans s s' ↔ (a.toCoreSV h).toTransSys.Trans s s' := by
    intro s s'
    refine (step_iff_functional h s s').trans ⟨?_, ?_⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, hcon _, Eq.symm hi⟩
  have hprop : ∀ s, a.toTransSys.Property s ↔ (a.toCoreSV h).toTransSys.Property s := by
    intro s
    refine (noBad_iff_functional h s).trans ⟨fun hb i => hb i (hcon _), fun hb i _ => hb i⟩
  constructor
  · intro hs s hr
    refine (hprop s).mp (hs s ?_)
    clear hs
    induction hr with
    | init hi => exact .init hi
    | step _ ht ih => exact .step ih ((hstep _ _).mpr ht)
  · intro hs s hr
    refine (hprop s).mpr (hs s ?_)
    clear hs
    induction hr with
    | init hi => exact .init hi
    | step _ ht ih => exact .step ih ((hstep _ _).mp ht)

end Aiger
end VmcCheck
