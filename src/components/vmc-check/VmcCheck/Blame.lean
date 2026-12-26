import VmcCheck.NCompose
import VmcCheck.Cex
import VmcCheck.Coi

/-!
# Verified localization of a failed compositional proof

When an obligation of a bundle cannot be proved, a `Blame` shows why.

* `top w`: `w` is a counterexample of the top circuit.
* `node i w r`: module `i` of the *design* violates its contract (`Node.ViolatedIn`).  `r` is an
  execution of the design in which the latches of the module follow the design and all others are
  arbitrary, so that they stand for any environment.  The guarantees that module `i` may use hold, and
  its own fails.  All of this is about nets of the design, so a wrong module circuit in the bundle
  cannot cause a blame.  `w` is the same execution on that circuit: no proof of it exists.
* `first i w h`: in addition, `h` is an execution of the whole design in which the guarantee of module
  `i` fails, before that of any other module (`FirstFailure`).  This rules out that the violation
  needs an environment which the module never sees in the design.

`checkComposeBlame_sound` is the soundness theorem.  `checkGlue_culprit` in `VmcCheck.NCompose` is a
completeness result: if the design is faulty and the modules fit together, a culprit exists.

If the modules are placed on a reduced circuit (`VmcCheck.Coi`), `checkCoiProjection_run` turns each
execution of it into one of the original circuit with the same values in the cone, and
`FirstFailure.lift` does this for a blame.  Both need an exact reduction.
-/

namespace VmcCheck

open VmcProto

/-! ## Executions -/

/-- `V 0`, ..., `V k` is an execution of `a` from reset, with all constraints before step `k`. -/
structure Aiger.Run (a : Aiger) (k : Nat) (V : Nat → Valuation) : Prop where
  init : a.InitState (a.stateOf (V 0))
  cons : ∀ t ≤ k, a.Consistent (V t)
  constr : ∀ t < k, a.ConstraintsHold (V t)
  step : ∀ t < k, a.stateOf (V (t + 1)) = a.nextOf (V t)

/-- **Module `n` violates its contract**: its guarantee fails in an execution in which all its
assumptions hold in the earlier cycles, and those assumed in the current cycle hold as well. -/
def Node.Violated (n : Node) : Prop :=
  ∃ k V, n.sub.Run k V ∧ n.sub.NowHold n.now.contains (V k) ∧ n.sub.BadHolds (V k)

theorem Aiger.Run.reach {a : Aiger} {k : Nat} {V : Nat → Valuation} (h : a.Run k V)
    (now : Nat → Bool) : ∀ t ≤ k, (a.sysIf now).Reach (a.stateOf (V t))
  | 0, _ => .init h.init
  | t + 1, ht => .step (h.reach now t (by omega))
      ⟨V t, h.cons t (by omega), rfl, h.constr t ht, h.step t ht⟩

/-- One more step. -/
theorem Aiger.Run.snoc {a : Aiger} {k : Nat} {V : Nat → Valuation} (h : a.Run k V)
    (hc : a.ConstraintsHold (V k)) {v : Valuation} (hv : a.Consistent v)
    (hs : a.stateOf v = a.nextOf (V k)) : a.Run (k + 1) fun t => if t ≤ k then V t else v := by
  refine ⟨by simpa using h.init, fun t _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · split
    · exact h.cons t ‹_›
    · exact hv
  · simp only [Nat.lt_succ_iff.mp ht, ite_true]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h' | rfl
    · exact h.constr t h'
    · exact hc
  · simp only [Nat.lt_succ_iff.mp ht, ite_true]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h' | rfl
    · simp only [Nat.succ_le_of_lt h', ite_true]; exact h.step t h'
    · simp only [Nat.not_succ_le_self, ite_false]; exact hs

theorem run_of_reach {a : Aiger} {now : Nat → Bool} {s : (a.sysIf now).State} (h : (a.sysIf now).Reach s) :
    ∀ v, a.Consistent v → a.stateOf v = s → ∃ k V, a.Run k V ∧ V k = v := by
  induction h with
  | init hi =>
    rintro v hv rfl
    exact ⟨0, fun _ => v, ⟨hi, fun _ _ => hv, nofun, nofun⟩, rfl⟩
  | step _ ht ih =>
    rintro v hv hs
    obtain ⟨u, hu, hus, hc, rfl⟩ := ht
    obtain ⟨k, V, hr, rfl⟩ := ih u hu hus
    exact ⟨k + 1, _, hr.snoc hc hv hs, by simp only [Nat.not_succ_le_self, ite_false]⟩

/-- A module violates its contract iff its obligation in a compositional proof is false. -/
theorem Node.violated_iff (n : Node) : n.Violated ↔ ¬ (n.sub.sysIf n.now.contains).Safe := by
  constructor
  · rintro ⟨k, V, hr, hn, hb⟩ hs
    exact hs _ (hr.reach _ k (Nat.le_refl k)) (V k) (hr.cons k (Nat.le_refl k)) rfl hn hb
  · refine fun hs => Classical.byContradiction fun hv => hs fun s hr v hc hst hn hb => hv ?_
    obtain ⟨k, V, hrun, rfl⟩ := run_of_reach hr v hc hst
    exact ⟨k, V, hrun, hn, hb⟩

/-! ## Contracts on the nets of the design -/

/-- `V 0`, ..., `V k` is an execution of `a` with an arbitrary environment: the gates and constraints of
`a` hold in every step, but only the latches in `own` start in reset and follow the circuit. -/
structure Aiger.OpenRun (a : Aiger) (own : Nat → Prop) (k : Nat) (V : Nat → Valuation) : Prop where
  cons : ∀ t ≤ k, a.Consistent (V t)
  constr : ∀ t ≤ k, a.ConstraintsHold (V t)
  init : ∀ j < a.numLatches, own j → ∀ b, a.latchInit j = some b → V 0 (a.latchVar j) = b
  step : ∀ t < k, ∀ j < a.numLatches, own j → V (t + 1) (a.latchVar j) = litVal (V t) (a.latchNext j)

/-- Variable `x` is a net of the circuit. -/
def Aiger.Defines (a : Aiger) (x : Nat) : Prop :=
  x = 0 ∨ x ∈ a.inputs ∨ (∃ l ∈ a.latches, l.var = x) ∨ ∃ g ∈ a.ands, g.var = x

/-- The latches of the host that belong to the module of `n`. -/
def Node.Owns (n : Node) (j : Nat) : Prop := ∃ b, (j, b) ∈ n.map.latch

/-- The declared guarantee of `n` holds. -/
def Node.Keeps (n : Node) (v : Valuation) : Prop := ∀ l ∈ n.guarantee, litVal v l = true

/-- All guarantees are declared, about nets of the host. -/
def Declared (host : Aiger) (nodes : List Node) : Prop :=
  ∀ n ∈ nodes, n.guarantee ≠ [] ∧ ∀ l ∈ n.guarantee, host.Defines (l / 2)

/-- Step `k` of `V` breaks the contract of `n`: its guarantee fails, those that it may use held in all
earlier steps, and those that it may use in the same cycle hold now. -/
def Node.Breaks (n : Node) (c : NComposeCert) (k : Nat) (V : Nat → Valuation) : Prop :=
  ¬ n.Keeps (V k) ∧ (∀ d ∈ c.same n, d.Keeps (V k)) ∧ ∀ t < k, ∀ d ∈ c.deps n, d.Keeps (V t)

/-- **The module of `n` in the design violates its contract**, for some environment that keeps the
assumptions of `n`.  The circuit `n.sub` in the bundle does not occur here. -/
def Node.ViolatedIn (n : Node) (host : Aiger) (c : NComposeCert) : Prop :=
  Declared host c.nodes ∧ ∃ k V, host.OpenRun n.Owns k V ∧ n.Breaks c k V

/-- **The guarantee of node `n` is the first to fail** in some execution of the host: at step `k`
that of `n` fails, and no guarantee fails before step `k`. -/
def FirstFailure (host : Aiger) (c : NComposeCert) (n : Node) : Prop :=
  Declared host c.nodes ∧ ∃ k V, host.Run k V ∧ host.ConstraintsHold (V k) ∧ n.Breaks c k V ∧
    ¬ n.Holds host (V k) ∧ ∀ t < k, ∀ m ∈ c.nodes, m.Holds host (V t) ∧ m.Keeps (V t)

/-- An execution of the whole circuit is one with a special environment. -/
theorem Aiger.Run.open {a : Aiger} {k : Nat} {V : Nat → Valuation} (h : a.Run k V)
    (hk : a.ConstraintsHold (V k)) (own : Nat → Prop) : a.OpenRun own k V :=
  ⟨h.cons, fun t ht => (Nat.lt_or_eq_of_le ht).elim (h.constr t) fun e => e ▸ hk,
    fun j hj _ b hb => h.init ⟨j, hj⟩ b hb, fun t ht j hj _ => congrFun (h.step t ht) ⟨j, hj⟩⟩

/-- The first module to fail violates its contract. -/
theorem FirstFailure.violatedIn {host : Aiger} {c : NComposeCert} {n : Node}
    (h : FirstFailure host c n) : n.ViolatedIn host c := by
  obtain ⟨hd, k, V, hr, hk, hb, _⟩ := h
  exact ⟨hd, k, V, hr.open hk _, hb⟩

/-! ## Executions of a reduced circuit -/

/-- The frame `w` of `full` has the values of the frame `v` of `red` in the cone.  Latches and inputs
determine all others. -/
structure CoiFrame (full red : Aiger) (c : CoiCert) (w v : Valuation) : Prop where
  latch : ∀ k < red.numLatches, w (full.latchVar (c.latchAt k)) = v (red.latchVar k)
  input : ∀ k < red.numInputs, w (full.inputVar (c.inputAt k)) = v (red.inputVar k)
  constr : red.ConstraintsHold v → full.ConstraintsHold w
  bad : red.BadHolds v → full.BadHolds w

section
variable {full red : Aiger} {c : CoiCert} {il ii idx : Array Nat}

theorem Cone.state_eq (hc : Cone full red c il ii idx) {v u : Valuation}
    (h : red.stateOf u = c.proj full red (full.stateOf v)) :
    ∀ k < red.numLatches, v (full.latchVar (c.latchAt k)) = u (red.latchVar k) := by
  intro k hk
  have := congrFun h ⟨k, hk⟩
  simp only [CoiCert.proj, (hc.latch k hk).lt, dite_true] at this
  exact this.symm

/-- An execution of `full` restricts to one of `red`. -/
theorem ConeSafe.run (hc : ConeSafe full red c il ii idx) (he : ConeExact full red c) {k : Nat}
    {V : Nat → Valuation} (hr : full.Run k V) :
    ∃ U, red.Run k U ∧ ∀ t ≤ k, (∀ j < red.numLatches, V t (full.latchVar (c.latchAt j)) = U t (red.latchVar j)) ∧
      (∀ j < red.numInputs, V t (full.inputVar (c.inputAt j)) = U t (red.inputVar j)) ∧
      (full.ConstraintsHold (V t) ↔ red.ConstraintsHold (U t)) ∧
      (full.BadHolds (V t) ↔ red.BadHolds (U t)) := by
  have : ∀ t, ∃ u, t ≤ k → red.Consistent u ∧ red.stateOf u = c.proj full red (full.stateOf (V t)) ∧
      (∀ j < red.numInputs, u (red.inputVar j) = V t (full.inputVar (c.inputAt j))) ∧
      c.Agree full (V t) u := by
    intro t
    by_cases ht : t ≤ k
    · obtain ⟨u, h⟩ := hc.down (hr.cons t ht); exact ⟨u, fun _ => h⟩
    · exact ⟨V t, fun h => absurd h ht⟩
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice this
  refine ⟨U, ⟨?_, fun t ht => (hU t ht).1, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [(hU 0 (Nat.zero_le k)).2.1]; exact hc.init_down hr.init
  · obtain ⟨hu, _, _, ha⟩ := hU t (Nat.le_of_lt ht)
    exact hc.constr hu ha (hr.constr t ht)
  · rw [(hU (t + 1) ht).2.1, hr.step t ht]
    exact hc.next (hU t (Nat.le_of_lt ht)).2.2.2
  · obtain ⟨hu, hs, hi, ha⟩ := hU t ht
    exact ⟨hc.state_eq hs, fun j hj => (hi j hj).symm, ⟨hc.constr hu ha, he.constr hu ha⟩,
      ⟨hc.bad hu ha, he.bad hu ha⟩⟩

/-- An execution of `red` extends to one of `full`. -/
theorem ConeExact.run (he : ConeExact full red c) (hc : Cone full red c il ii idx) {k : Nat}
    {V : Nat → Valuation} (hr : red.Run k V) :
    ∃ W, full.Run k W ∧ ∀ t ≤ k, CoiFrame full red c (W t) (V t) := by
  suffices ∀ m ≤ k, ∃ W, full.Run m W ∧ c.proj full red (full.stateOf (W m)) = red.stateOf (V m) ∧
      c.Agree full (W m) (V m) ∧ ∀ t ≤ m, CoiFrame full red c (W t) (V t) by
    obtain ⟨W, h, _, _, hf⟩ := this k (Nat.le_refl k)
    exact ⟨W, h, hf⟩
  have frame : ∀ {t v}, t ≤ k → c.proj full red (full.stateOf v) = red.stateOf (V t) →
      (∀ j < red.numInputs, V t (red.inputVar j) = v (full.inputVar (c.inputAt j))) →
      c.Agree full v (V t) → CoiFrame full red c v (V t) := fun ht hs hi ha =>
    ⟨hc.state_eq hs.symm, fun j hj => (hi j hj).symm, he.constr (hr.cons _ ht) ha, he.bad (hr.cons _ ht) ha⟩
  intro m
  induction m with
  | zero =>
    intro hm
    obtain ⟨s, hs, hi⟩ := hc.init_up hr.init
    obtain ⟨v, hv, rfl, hin, ha⟩ := hc.up (hr.cons 0 hm) hs
    exact ⟨fun _ => v, ⟨hi, fun _ _ => hv, nofun, nofun⟩, hs, ha,
      fun t ht => by obtain rfl := Nat.le_zero.mp ht; exact frame hm hs hin ha⟩
  | succ m ih =>
    intro hm
    obtain ⟨W, hW, _, ha, hf⟩ := ih (by omega)
    have hs := (hc.next ha).trans (hr.step m hm).symm
    obtain ⟨v, hv, hst, hin, ha'⟩ := hc.up (hr.cons _ hm) hs
    have hs' : c.proj full red (full.stateOf v) = red.stateOf (V (m + 1)) := by rw [hst, hs]
    have hcon := he.constr (hr.cons m (by omega)) ha (hr.constr m hm)
    refine ⟨_, hW.snoc hcon hv hst, ?_⟩
    simp only [Nat.not_succ_le_self, ite_false]
    refine ⟨hs', ha', fun t ht => ?_⟩
    split
    · exact hf t ‹_›
    · obtain rfl : t = m + 1 := by omega
      exact frame hm hs' hin ha'

/-- The latches of the original circuit that correspond to those in `own`. -/
def CoiCert.lift (c : CoiCert) (red : Aiger) (own : Nat → Prop) (j : Nat) : Prop :=
  ∃ k < red.numLatches, own k ∧ c.latchAt k = j

/-- An execution of `full` with an open environment restricts to one of `red`. -/
theorem ConeSafe.openRun (hc : ConeSafe full red c il ii idx) (he : ConeExact full red c) {k : Nat}
    {own : Nat → Prop} {V : Nat → Valuation} (hr : full.OpenRun own k V) :
    ∃ U, red.OpenRun (fun j => own (c.latchAt j)) k U ∧ ∀ t ≤ k,
      (∀ j < red.numLatches, V t (full.latchVar (c.latchAt j)) = U t (red.latchVar j)) ∧
      (∀ j < red.numInputs, V t (full.inputVar (c.inputAt j)) = U t (red.inputVar j)) ∧
      (full.ConstraintsHold (V t) ↔ red.ConstraintsHold (U t)) ∧
      (full.BadHolds (V t) ↔ red.BadHolds (U t)) := by
  have : ∀ t, ∃ u, t ≤ k → red.Consistent u ∧ red.stateOf u = c.proj full red (full.stateOf (V t)) ∧
      (∀ j < red.numInputs, u (red.inputVar j) = V t (full.inputVar (c.inputAt j))) ∧
      c.Agree full (V t) u := by
    intro t
    by_cases ht : t ≤ k
    · obtain ⟨u, h⟩ := hc.down (hr.cons t ht); exact ⟨u, fun _ => h⟩
    · exact ⟨V t, fun h => absurd h ht⟩
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice this
  have hl : ∀ t ≤ k, ∀ j < red.numLatches, V t (full.latchVar (c.latchAt j)) = U t (red.latchVar j) :=
    fun t ht => hc.state_eq (hU t ht).2.1
  refine ⟨U, ⟨fun t ht => (hU t ht).1, fun t ht => ?_, fun j hj ho b hb => ?_, fun t ht j hj ho => ?_⟩,
    fun t ht => ⟨hl t ht, fun j hj => ((hU t ht).2.2.1 j hj).symm, ?_, ?_⟩⟩
  · exact hc.constr (hU t ht).1 (hU t ht).2.2.2 (hr.constr t ht)
  · rw [← hl 0 (Nat.zero_le k) j hj]
    exact hr.init _ (hc.latch j hj).lt ho b ((hc.latch j hj).init.trans hb)
  · rw [← hl (t + 1) ht j hj, hr.step t ht _ (hc.latch j hj).lt ho]
    exact (hU t (Nat.le_of_lt ht)).2.2.2 _ (full.latchNext_used (hc.latch j hj).lt) _ (hc.latch j hj).next
  · exact ⟨hc.constr (hU t ht).1 (hU t ht).2.2.2, he.constr (hU t ht).1 (hU t ht).2.2.2⟩
  · exact ⟨hc.bad (hU t ht).1 (hU t ht).2.2.2, he.bad (hU t ht).1 (hU t ht).2.2.2⟩

/-- An execution of `red` with an open environment extends to one of `full`. -/
theorem ConeExact.openRun (he : ConeExact full red c) (hc : Cone full red c il ii idx) {k : Nat}
    {own : Nat → Prop} {V : Nat → Valuation} (hr : red.OpenRun own k V) :
    ∃ W, full.OpenRun (c.lift red own) k W ∧ ∀ t ≤ k, CoiFrame full red c (W t) (V t) := by
  have : ∀ t, ∃ w, t ≤ k → full.Consistent w ∧ CoiFrame full red c w (V t) ∧ c.Agree full w (V t) := by
    intro t
    by_cases ht : t ≤ k
    · -- the latches outside the cone are free, so `0` will do
      let s : full.State := fun j => if (il.getD j 0) < red.numLatches ∧ c.latchAt (il.getD j 0) = j
        then V t (red.latchVar (il.getD j 0)) else false
      have hs : c.proj full red s = red.stateOf (V t) := by
        funext i
        have h := hc.latch i i.isLt
        simp only [CoiCert.proj, h.lt, dite_true, s, h.inv, i.isLt, true_and, ite_true, Aiger.stateOf]
      obtain ⟨w, hw, hst, hin, ha⟩ := hc.up (hr.cons t ht) hs
      exact ⟨w, fun _ => ⟨hw, ⟨hc.state_eq (by rw [hst, hs]), fun j hj => (hin j hj).symm,
        he.constr (hr.cons t ht) ha, he.bad (hr.cons t ht) ha⟩, ha⟩⟩
    · exact ⟨V t, fun h => absurd h ht⟩
  obtain ⟨W, hW⟩ := Classical.axiomOfChoice this
  refine ⟨W, ⟨fun t ht => (hW t ht).1, fun t ht => (hW t ht).2.1.constr (hr.constr t ht), ?_, ?_⟩,
    fun t ht => (hW t ht).2.1⟩
  · rintro _ _ ⟨j, hj, ho, rfl⟩ b hb
    rw [(hW 0 (Nat.zero_le k)).2.1.latch j hj]
    exact hr.init j hj ho b ((hc.latch j hj).init.symm.trans hb)
  · rintro t ht _ hlt ⟨j, hj, ho, rfl⟩
    rw [(hW (t + 1) ht).2.1.latch j hj, hr.step t ht j hj ho]
    exact ((hW t (Nat.le_of_lt ht)).2.2 _ (full.latchNext_used hlt) _ (hc.latch j hj).next).symm

/-- `checkCoiProjection_run` for executions with an open environment. -/
theorem checkCoiProjection_openRun (h : checkCoiProjection full red c = true) {k : Nat}
    {own : Nat → Prop} {V : Nat → Valuation} (hr : red.OpenRun own k V) :
    ∃ W, full.OpenRun (c.lift red own) k W ∧ ∀ t ≤ k, CoiFrame full red c (W t) (V t) := by
  obtain ⟨hm, he, _, _, _, hc⟩ := checkCoiProjection_spec h
  rcases mergeOk_spec hm with e | ⟨hn, hi, he', _, _, _, hm⟩
  · rw [e] at he hc; exact he.openRun hc.toCone hr
  · obtain ⟨U, hU, h1⟩ := hm.openRun he' hr
    obtain ⟨W, hW, h2⟩ := he.openRun hc.toCone hU
    refine ⟨W, ⟨hW.cons, hW.constr, fun j hj ho => hW.init j hj ?_, fun t ht j hj ho => hW.step t ht j hj ?_⟩,
      fun t ht => ?_⟩
    any_goals
      obtain ⟨i, hi, ho, e⟩ := ho
      exact ⟨i, Nat.lt_of_lt_of_eq hi hn.symm, by simpa only [CoiCert.merging_latchAt hi] using ho, e⟩
    obtain ⟨a1, a2, a3, a4⟩ := h1 t ht
    have b := h2 t ht
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun h => b.constr (a3.mp h), fun h => b.bad (a4.mp h)⟩
    · have hj' := Nat.lt_of_lt_of_eq hj hn.symm
      rw [b.latch j hj', ← a1 j hj', CoiCert.merging_latchAt hj]
    · have hj' := Nat.lt_of_lt_of_eq hj hi.symm
      rw [b.input j hj', ← a2 j hj', CoiCert.merging_inputAt hj]

/-- **Every execution of an exact reduction is the cone of an execution of the original circuit.** -/
theorem checkCoiProjection_run (h : checkCoiProjection full red c = true) {k : Nat}
    {V : Nat → Valuation} (hr : red.Run k V) :
    ∃ W, full.Run k W ∧ ∀ t ≤ k, CoiFrame full red c (W t) (V t) := by
  obtain ⟨hm, he, _, _, _, hc⟩ := checkCoiProjection_spec h
  rcases mergeOk_spec hm with e | ⟨hn, hi, he', _, _, _, hm⟩
  · rw [e] at he hc; exact he.run hc.toCone hr
  · obtain ⟨U, hU, h1⟩ := hm.run he' hr
    obtain ⟨W, hW, h2⟩ := he.run hc.toCone hU
    refine ⟨W, hW, fun t ht => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h1 t ht
    have b := h2 t ht
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun h => b.constr (a3.mp h), fun h => b.bad (a4.mp h)⟩
    · have hj' := Nat.lt_of_lt_of_eq hj hn.symm
      rw [b.latch j hj', ← a1 j hj', CoiCert.merging_latchAt hj]
    · have hj' := Nat.lt_of_lt_of_eq hj hi.symm
      rw [b.input j hj', ← a2 j hj', CoiCert.merging_inputAt hj]

end

/-- An execution of the extended circuit is one of `top`. -/
theorem extend_run {top : Aiger} {m : Monitor} {k : Nat} {V : Nat → Valuation}
    (h : (extend top m).Run k V) : top.Run k V := by
  have hv : ∀ j : Fin top.numLatches, (extend top m).latchVar j = top.latchVar j := fun j => by
    simp only [Aiger.latchVar, extend_latch j.isLt]
  have hle := extend_numLatches (top := top) (m := m)
  refine ⟨fun j b hb => ?_, fun t ht => ⟨(h.cons t ht).1, fun g hg => (h.cons t ht).2 g ?_⟩,
    h.constr, fun t ht => funext fun j => ?_⟩
  · have := h.init ⟨j, Nat.lt_of_lt_of_le j.isLt hle⟩ b (by
      simpa only [Aiger.latchInit, extend_latch j.isLt] using hb)
    simpa only [Aiger.stateOf, hv j] using this
  · simp [extend, hg]
  · have := congrFun (h.step t ht) ⟨j, Nat.lt_of_lt_of_le j.isLt hle⟩
    simpa only [Aiger.stateOf, Aiger.nextOf, hv j, Aiger.latchNext, extend_latch j.isLt] using this

theorem extend_openRun {top : Aiger} {m : Monitor} {own : Nat → Prop} {k : Nat} {V : Nat → Valuation}
    (h : (extend top m).OpenRun own k V) : top.OpenRun own k V := by
  have hle := extend_numLatches (top := top) (m := m)
  refine ⟨fun t ht => ⟨(h.cons t ht).1, fun g hg => (h.cons t ht).2 g (by simp [extend, hg])⟩, h.constr,
    fun j hj ho b hb => ?_, fun t ht j hj ho => ?_⟩
  · have := h.init j (Nat.lt_of_lt_of_le hj hle) ho b (by simpa only [Aiger.latchInit, extend_latch hj] using hb)
    simpa only [Aiger.latchVar, extend_latch hj] using this
  · have := h.step t ht j (Nat.lt_of_lt_of_le hj hle) ho
    simpa only [Aiger.latchVar, Aiger.latchNext, extend_latch hj] using this

/-- `Node.ViolatedIn` for modules on the reduced circuit `red`, extended by a monitor to `host`: the
module violates its contract **in an execution `W` of the original circuit `full`** with an open
environment.  `V` has the values of the cone in `W`, and those of the monitor. -/
def Node.ViolatedInFull (n : Node) (full red : Aiger) (coi : CoiCert) (host : Aiger) (c : NComposeCert) :
    Prop :=
  Declared host c.nodes ∧ ∃ k W V, full.OpenRun (coi.lift red n.Owns) k W ∧ host.OpenRun n.Owns k V ∧
    (∀ t ≤ k, CoiFrame full red coi (W t) (V t)) ∧ n.Breaks c k V

/-- `FirstFailure` for modules on the reduced circuit `red`, extended by a monitor to `host`: **in
some execution `W` of the original circuit `full`** the guarantee of `n` is the first to fail.  `V` has
the values of the cone in `W`, and those of the monitor. -/
def FirstFailureIn (full red : Aiger) (coi : CoiCert) (host : Aiger) (c : NComposeCert) (n : Node) :
    Prop :=
  Declared host c.nodes ∧ ∃ k W V, full.Run k W ∧ full.ConstraintsHold (W k) ∧ host.Run k V ∧
    (∀ t ≤ k, CoiFrame full red coi (W t) (V t)) ∧ n.Breaks c k V ∧ ¬ n.Holds host (V k) ∧
    ∀ t < k, ∀ m ∈ c.nodes, m.Holds host (V t) ∧ m.Keeps (V t)

theorem Node.ViolatedIn.lift {full red : Aiger} {coi : CoiCert} (hc : checkCoiProjection full red coi = true)
    {m : Monitor} {c : NComposeCert} {n : Node} (h : n.ViolatedIn (extend red m) c) :
    n.ViolatedInFull full red coi (extend red m) c := by
  obtain ⟨hd, k, V, hr, hb⟩ := h
  obtain ⟨W, hW, hF⟩ := checkCoiProjection_openRun hc (extend_openRun hr)
  exact ⟨hd, k, W, V, hW, hr, hF, hb⟩

/-- **A blame for an exact reduction is one for the original circuit.** -/
theorem FirstFailure.lift {full red : Aiger} {coi : CoiCert} (hc : checkCoiProjection full red coi = true)
    {m : Monitor} {c : NComposeCert} {n : Node} (h : FirstFailure (extend red m) c n) :
    FirstFailureIn full red coi (extend red m) c n := by
  obtain ⟨hd, k, V, hr, hk, hb⟩ := h
  obtain ⟨W, hW, hF⟩ := checkCoiProjection_run hc (extend_run hr)
  exact ⟨hd, k, W, V, hW, (hF k (Nat.le_refl k)).constr hk, hr, hF, hb⟩

/-! ## Checking an execution of the host -/

/-- The module of `n`, simulated on the values of the host. -/
def Node.view (n : Node) (host : Aiger) (gates : List AndGate) (v : Array Bool) : Array Bool :=
  n.sub.simulate gates
    ((Array.range n.sub.numLatches).map fun k => litVal (arrVal v) (n.map.curLit host k))
    ((Array.range n.sub.numInputs).map fun k => litVal (arrVal v) (n.map.inputAt k))

/-- `u` is the valuation of the module of `n` that the host valuation `v` drives. -/
def Node.drivesB (n : Node) (host : Aiger) (v u : Array Bool) : Bool :=
  arrVal u 0 == false &&
  n.sub.ands.all (fun g => arrVal u g.var == (litVal (arrVal u) g.rhs0 && litVal (arrVal u) g.rhs1)) &&
  (List.range n.sub.numLatches).all (fun k =>
    arrVal u (n.sub.latchVar k) == litVal (arrVal v) (n.map.curLit host k)) &&
  (List.range n.sub.numInputs).all (fun k =>
    arrVal u (n.sub.inputVar k) == litVal (arrVal v) (n.map.inputAt k))

/-- The guarantee of `n` holds (`good`) or fails for the host valuation `v`. -/
def Node.checkHolds (n : Node) (host : Aiger) (gates : List AndGate) (good : Bool) (v : Array Bool) :
    Bool :=
  let u := n.view host gates v
  n.sub.wf && n.drivesB host v u && (n.sub.badLits.any (litVal (arrVal u)) == !good)

/-- The declared guarantee of `n` holds for the host valuation `v`. -/
def Node.keepsB (n : Node) (v : Array Bool) : Bool := n.guarantee.all (litVal (arrVal v))

/-- The guarantees that `n` uses in the current cycle hold, and its own fails. -/
def Node.breaksB (n : Node) (c : NComposeCert) (v : Array Bool) : Bool :=
  !n.keepsB v && (c.same n).all (·.keepsB v)

/-- Checker for `Declared`. -/
def declaredB (host : Aiger) (nodes : List Node) : Bool :=
  let nets := Std.HashSet.ofList (0 :: (host.inputs.toList ++ (host.latches.toList.map (·.var) ++
    host.ands.toList.map (·.var))))
  nodes.all fun n => !n.guarantee.isEmpty && n.guarantee.all fun l => nets.contains (l / 2)

/-- Replay an execution of the host; `good` is checked in every step but the last, `last` there. -/
def walk (host : Aiger) (gates : List AndGate) (good last : Array Bool → Bool) :
    Array Bool → List (Array Bool) → Bool
  | _, [] => false
  | st, i :: is =>
    let v := host.simulate gates st i
    host.frameOk (Aiger.sel false) st i v &&
    if is.isEmpty then last v else good v && walk host gates good last (host.nextArr v) is

/-- Checker for `FirstFailure`.  Modules are simulated in every step. -/
def checkFirstFailure (host : Aiger) (c : NComposeCert) (n : Node) (w : Witness) : Bool :=
  let views := c.nodes.map fun m => (m, m.sub.orderedGates m.sub.topoOrder)
  declaredB host c.nodes && host.initOk w.init &&
  walk host (host.orderedGates host.topoOrder)
    (fun v => views.all fun (m, gates) => m.checkHolds host gates true v && m.keepsB v)
    (fun v => n.checkHolds host (n.sub.orderedGates n.sub.topoOrder) false v && n.breaksB c v)
    w.init w.inputs

/-- The states and inputs of an execution of the host with an open environment. -/
abbrev Frames := List (Array Bool × Array Bool)

/-- Replay an execution with an open environment.  `enter` checks the state of the first step, and
`follows` that of each other step against the next state of the step before. -/
def openWalk (host : Aiger) (gates : List AndGate) (follows : Array Bool → Array Bool → Bool)
    (good last : Array Bool → Bool) : (Array Bool → Bool) → Frames → Bool
  | _, [] => false
  | enter, (st, i) :: fs =>
    let v := host.simulate gates st i
    enter st && host.frameOk (Aiger.sel false) st i v &&
    if fs.isEmpty then last v else
      good v && openWalk host gates follows good last (follows (host.nextArr v)) fs

/-- Checker for `Node.ViolatedIn`.  The circuit `n.sub` is not used. -/
def checkViolatedIn (host : Aiger) (c : NComposeCert) (n : Node) (fs : Frames) : Bool :=
  let own := n.map.latch.toList.map (·.1)
  let ds := c.deps n
  declaredB host c.nodes &&
  openWalk host (host.orderedGates host.topoOrder)
    (fun next st => own.all fun j => decide (host.numLatches ≤ j) || st.getD j false == next.getD j false)
    (fun v => ds.all (·.keepsB v)) (n.breaksB c)
    (fun st => own.all fun j => decide (host.numLatches ≤ j) || match host.latchInit j with
      | none => true
      | some b => st.getD j false == b) fs

theorem Node.drivesB_sound {n : Node} {host : Aiger} {v u : Array Bool} (h0 : arrVal v 0 = false)
    (h : n.drivesB host v u = true) : n.map.Drives host n.sub (arrVal v) (arrVal u) := by
  simp only [Node.drivesB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨h1, h2⟩, funext fun k => (h3 k k.isLt).trans (PortMap.curLit_val n.sub n.map h0 k), h4⟩

/-- The module's valuation is determined by the host's, so one simulation decides the guarantee. -/
theorem Node.checkHolds_sound {n : Node} {host : Aiger} {gates : List AndGate} {good : Bool}
    {v : Array Bool} (h0 : arrVal v 0 = false) (h : n.checkHolds host gates good v = true) :
    n.Holds host (arrVal v) ↔ good = true := by
  simp only [Node.checkHolds, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hwf, hd⟩, hb⟩ := h
  have hd := Node.drivesB_sound h0 hd
  have hbad : n.sub.BadHolds (arrVal (n.view host gates v)) ↔ good = false := by
    rw [← Bool.not_eq_true', ← hb]; simp [Aiger.BadHolds, List.any_eq_true]
  constructor
  · intro h
    have := h _ hd
    rw [hbad] at this; simpa using this
  · rintro rfl u hu ⟨l, hl, hlv⟩
    refine absurd (hbad.mp ⟨l, hl, ?_⟩) (by simp)
    rw [← hlv]
    exact Aiger.wf_unique hwf hd.cons hu.cons (hd.state.trans hu.state.symm)
      (funext fun k => (hd.input k k.isLt).trans (hu.input k k.isLt).symm) l (n.sub.bad_used hl)

theorem walk_sound {host : Aiger} {gates : List AndGate} {good last : Array Bool → Bool} :
    ∀ {is : List (Array Bool)} {st : Array Bool}, walk host gates good last st is = true →
      ∃ (k : Nat) (A : Nat → Array Bool), host.stateOf (arrVal (A 0)) = host.stateArr st ∧
        (∀ t ≤ k, host.Consistent (arrVal (A t)) ∧ host.ConstraintsHold (arrVal (A t))) ∧
        (∀ t < k, host.stateOf (arrVal (A (t + 1))) = host.nextOf (arrVal (A t)) ∧ good (A t) = true) ∧
        last (A k) = true
  | [], _, h => by cases h
  | i :: is, st, h => by
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    obtain ⟨hc, hs, _, hk⟩ := frameOk_spec hf
    have hk := nowHold_all.mp hk
    split at h
    · exact ⟨0, fun _ => _, hs, fun _ _ => ⟨hc, hk⟩, nofun, h⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, A, h0, h1, h2, h3⟩ := walk_sound h.2
      refine ⟨k + 1, fun t => match t with | 0 => _ | t + 1 => A t, hs, ?_, ?_, h3⟩
      · rintro (_ | t) ht
        · exact ⟨hc, hk⟩
        · exact h1 t (by omega)
      · rintro (_ | t) ht
        · exact ⟨h0.trans (nextArr_spec host _), h.1⟩
        · exact h2 t (by omega)

theorem Node.keepsB_iff {n : Node} {v : Array Bool} : n.keepsB v = true ↔ n.Keeps (arrVal v) := by
  simp [Node.keepsB, Node.Keeps, List.all_eq_true]

theorem Node.breaksB_sound {n : Node} {c : NComposeCert} {v : Array Bool} (h : n.breaksB c v = true) :
    ¬ n.Keeps (arrVal v) ∧ ∀ d ∈ c.same n, d.Keeps (arrVal v) := by
  simp only [Node.breaksB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨fun hk => by rw [Node.keepsB_iff.mpr hk] at h; exact absurd h.1 (by simp),
    fun d hd => Node.keepsB_iff.mp (h.2 d hd)⟩

theorem declaredB_sound {host : Aiger} {nodes : List Node} (h : declaredB host nodes = true) :
    Declared host nodes := by
  intro n hn
  simp only [declaredB, List.all_eq_true, Bool.and_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨fun e => by simp [e] at h1, fun l hl => ?_⟩
  have := h2 l hl
  simp only [List.mem_cons, List.mem_append, List.mem_map, Array.mem_toList_iff] at this
  exact this

theorem openWalk_sound {host : Aiger} {gates : List AndGate} {follows : Array Bool → Array Bool → Bool}
    {good last : Array Bool → Bool} :
    ∀ {fs : Frames} {enter : Array Bool → Bool}, openWalk host gates follows good last enter fs = true →
      ∃ (k : Nat) (A S : Nat → Array Bool), enter (S 0) = true ∧
        (∀ t ≤ k, host.Consistent (arrVal (A t)) ∧ host.ConstraintsHold (arrVal (A t)) ∧
          host.stateOf (arrVal (A t)) = host.stateArr (S t)) ∧
        (∀ t < k, follows (host.nextArr (A t)) (S (t + 1)) = true ∧ good (A t) = true) ∧
        last (A k) = true
  | [], _, h => by cases h
  | (st, i) :: fs, enter, h => by
    simp only [openWalk, Bool.and_eq_true] at h
    obtain ⟨⟨he, hf⟩, h⟩ := h
    obtain ⟨hc, hs, _, hk⟩ := frameOk_spec hf
    have hk := nowHold_all.mp hk
    split at h
    · exact ⟨0, fun _ => _, fun _ => st, he, fun _ _ => ⟨hc, hk, hs⟩, nofun, h⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, A, S, h0, h1, h2, h3⟩ := openWalk_sound h.2
      refine ⟨k + 1, fun t => match t with | 0 => host.simulate gates st i | t + 1 => A t,
        fun t => match t with | 0 => st | t + 1 => S t, he, ?_, ?_, h3⟩
      · rintro (_ | t) ht
        · exact ⟨hc, hk, hs⟩
        · exact h1 t (by omega)
      · rintro (_ | t) ht
        · exact ⟨h0, h.1⟩
        · exact h2 t (by omega)

/-- **An accepted execution shows that the module in the design violates its contract.** -/
theorem checkViolatedIn_sound {host : Aiger} {c : NComposeCert} {n : Node} {fs : Frames}
    (h : checkViolatedIn host c n fs = true) : n.ViolatedIn host c := by
  simp only [checkViolatedIn, Bool.and_eq_true] at h
  obtain ⟨hd, h⟩ := h
  obtain ⟨k, A, S, h0, h1, h2, h3⟩ := openWalk_sound h
  have hb := Node.breaksB_sound h3
  have state : ∀ t ≤ k, ∀ j < host.numLatches, arrVal (A t) (host.latchVar j) = (S t).getD j false :=
    fun t ht j hj => congrFun (h1 t ht).2.2 ⟨j, hj⟩
  have owned : ∀ {j}, n.Owns j → j ∈ n.map.latch.toList.map (·.1) := fun ⟨b, hb⟩ =>
    List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr hb, rfl⟩
  refine ⟨declaredB_sound hd, k, fun t => arrVal (A t), ⟨fun t ht => (h1 t ht).1, fun t ht => (h1 t ht).2.1,
    fun j hj ho b hb => ?_, fun t ht j hj ho => ?_⟩, hb.1, hb.2, fun t ht d hm => ?_⟩
  · have := List.all_eq_true.mp h0 j (owned ho)
    rw [hb] at this
    rw [state 0 (Nat.zero_le k) j hj]
    simpa [Nat.not_le.mpr hj] using this
  · have := List.all_eq_true.mp (h2 t ht).1 j (owned ho)
    rw [state (t + 1) ht j hj]
    have e := congrFun (nextArr_spec host (A t)) ⟨j, hj⟩
    simp only [Aiger.stateArr, Aiger.nextOf] at e
    rw [← e]
    simpa [Nat.not_le.mpr hj] using this
  · exact Node.keepsB_iff.mp (List.all_eq_true.mp (h2 t ht).2 d hm)

theorem checkFirstFailure_sound {host : Aiger} {c : NComposeCert} {n : Node} {w : Witness}
    (h : checkFirstFailure host c n w = true) : FirstFailure host c n := by
  simp only [checkFirstFailure, Bool.and_eq_true] at h
  obtain ⟨⟨hd, hi⟩, h⟩ := h
  obtain ⟨k, A, h0, h1, h2, h3⟩ := walk_sound h
  simp only [Bool.and_eq_true, List.all_map, List.all_eq_true, Function.comp_apply] at h2 h3
  have hb := Node.breaksB_sound h3.2
  refine ⟨declaredB_sound hd, k, fun t => arrVal (A t), ⟨?_, fun t ht => (h1 t ht).1,
    fun t ht => (h1 t (by omega)).2, fun t ht => (h2 t ht).1⟩, (h1 k (Nat.le_refl k)).2,
    ⟨hb.1, hb.2, fun t ht d hm => Node.keepsB_iff.mp ((h2 t ht).2 d (NComposeCert.mem_pick hm)).2⟩,
    ?_, fun t ht m hm => ⟨?_, Node.keepsB_iff.mp ((h2 t ht).2 m hm).2⟩⟩
  · rw [h0]
    intro j b hb
    have := List.all_eq_true.mp hi j (List.mem_range.mpr j.isLt)
    rw [hb] at this
    exact (beq_iff_eq.mp this : _)
  · rw [Node.checkHolds_sound (h1 k (Nat.le_refl k)).1.1 h3.1]; simp
  · exact (Node.checkHolds_sound (h1 t (by omega)).1.1 ((h2 t ht).2 m hm).1).mpr rfl

/-! ## Certificates -/

/-- The reason for a failed proof. -/
inductive Blame where
  | top (w : Witness)
  | node (i : Nat) (w : Witness) (r : Frames)
  | first (i : Nat) (w h : Witness)

/-- **Checker for the reason of a failed compositional proof.** -/
def checkComposeBlame (top : Aiger) (c : NComposeCert) : Blame → Bool
  | .top w => checkAigerCex top w
  | .node i w r => match c.nodes[i]? with
    | some n => checkAigerCexIf n.now.contains n.sub w && checkViolatedIn (c.host top) c n r
    | none => false
  | .first i w h => match c.nodes[i]? with
    | some n => checkAigerCexIf n.now.contains n.sub w && checkFirstFailure (c.host top) c n h
    | none => false

/-- What a `Blame` claims. -/
def Blame.Holds (top : Aiger) (c : NComposeCert) : Blame → Prop
  | .top _ => ¬ top.toTransSys.Safe
  | .node i _ _ => ∃ n : Node, c.nodes[i]? = some n ∧ n.Violated ∧ n.ViolatedIn (c.host top) c
  | .first i _ _ => ∃ n : Node, c.nodes[i]? = some n ∧ n.Violated ∧ FirstFailure (c.host top) c n

theorem checkComposeBlame_holds {top : Aiger} {c : NComposeCert} {b : Blame}
    (h : checkComposeBlame top c b = true) : b.Holds top c := by
  cases b <;> simp only [checkComposeBlame] at h
  · exact checkAigerCex_sound h
  · split at h
    · rename_i n hn
      simp only [Bool.and_eq_true] at h
      exact ⟨n, hn, n.violated_iff.mpr (checkAigerCexIf_sound h.1), checkViolatedIn_sound h.2⟩
    · cases h
  · split at h
    · rename_i n hn
      simp only [Bool.and_eq_true] at h
      exact ⟨n, hn, n.violated_iff.mpr (checkAigerCexIf_sound h.1), checkFirstFailure_sound h.2⟩
    · cases h

/-- **Soundness of blame**: an accepted certificate means that the top circuit is unsafe, or that a
module of it violates its contract. -/
theorem checkComposeBlame_sound {top : Aiger} {c : NComposeCert} {b : Blame}
    (h : checkComposeBlame top c b = true) :
    ¬ top.toTransSys.Safe ∨ ∃ (i : Nat) (n : Node), c.nodes[i]? = some n ∧ n.Violated ∧
      n.ViolatedIn (c.host top) c := by
  have := checkComposeBlame_holds h
  cases b with
  | top => exact .inl this
  | node i => obtain ⟨n, hn, hv⟩ := this; exact .inr ⟨i, n, hn, hv⟩
  | first i => obtain ⟨n, hn, hv, hf⟩ := this; exact .inr ⟨i, n, hn, hv, hf.violatedIn⟩

/-- A blamed obligation cannot be proved: no certificate for it is accepted. -/
theorem Node.no_cert_of_violated {n : Node} (h : n.Violated) (s : SafetyCert) :
    checkSafetyCertIf n.now.contains n.sub s = false :=
  Bool.eq_false_iff.mpr fun hs => n.violated_iff.mp h (checkSafetyCertIf_sound hs)

/-! ## Finding the culprit -/

/-- *Untrusted*: the execution of the module of `n` in one of the host, given the valuations of all steps. -/
def Node.witness (n : Node) (host : Aiger) (vals : List (Array Bool)) : Witness :=
  { init := (Array.range n.sub.numLatches).map fun k => litVal (arrVal (vals.headD #[])) (n.map.curLit host k)
    inputs := vals.map fun v => (Array.range n.sub.numInputs).map fun k => litVal (arrVal v) (n.map.inputAt k) }

/-- *Untrusted*: read a witness for obligation `i`.  Its state has the latches of the module, in the order
of the host.  In every step, the inputs are followed by the values of all other latches. -/
def openBlame (top : Aiger) (c : NComposeCert) (i : Nat) (w : Witness) : Except String Blame := do
  let host := c.host top
  let n := c.nodes.getD i default
  let own := n.map.latch.foldl (fun (t : Array Bool) (j, _) => t.setIfInBounds j true)
    (Array.replicate host.numLatches false)
  let (mine, others) := (List.range host.numLatches).partition (own.getD · false)
  unless w.init.size = mine.length do
    throw s!"the witness has {w.init.size} latches, and the module {mine.length}"
  let place := fun (t : Array Bool) (js : List Nat) (vs : Array Bool) (at_ : Nat) =>
    js.zipIdx.foldl (fun (t : Array Bool) (j, k) => t.setIfInBounds j (vs.getD (at_ + k) false)) t
  let gates := host.orderedGates host.topoOrder
  let mut st := place (Array.replicate host.numLatches false) mine w.init 0
  let mut frames : Array (Array Bool × Array Bool) := #[]
  let mut vals : Array (Array Bool) := #[]
  for x in w.inputs do
    unless x.size = host.numInputs + others.length do
      throw s!"step {vals.size} of the witness has {x.size} inputs instead of {host.numInputs} and {others.length} latches of other modules"
    st := place st others x host.numInputs
    let input := x.extract 0 host.numInputs
    let v := host.simulate gates st input
    frames := frames.push (st, input)
    vals := vals.push v
    st := host.nextArr v
  return .node i (n.witness host vals.toList) frames.toList

/-- *Untrusted*: replay an execution of the top circuit and blame the modules whose guarantees fail
first.  Within a cycle, a module comes after those that it may use in the same cycle. -/
def findBlame (top : Aiger) (c : NComposeCert) (w : Witness) : List Blame := Id.run do
  let host := c.host top
  let hostInit := w.init ++ c.monitor.circuit.latches.map fun l => l.init.getD false
  let gates := host.orderedGates host.topoOrder
  let nodes := c.nodes.toArray.zipIdx.qsort fun x y => y.1.hop < x.1.hop
  let mut st := hostInit
  let mut vals : Array (Array Bool) := #[]
  for i in w.inputs do
    let v := host.simulate gates st i
    vals := vals.push v
    let failing := nodes.filter fun (n, _) => !n.keepsB v
    if !failing.isEmpty then
      return failing.toList.map fun (n, j) => .first j (n.witness host vals.toList)
        { init := hostInit, inputs := w.inputs.take vals.size }
    st := host.nextArr v
  return []

end VmcCheck
