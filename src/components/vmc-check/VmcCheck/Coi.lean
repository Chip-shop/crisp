import VmcCheck.Lrat
import VmcCheck.Wf
import Std.Data.HashSet

/-!
# Verified cone-of-influence reduction

Model checkers drop the latches, inputs and gates that the property does not depend on.  A `CoiCert`
says where every part of the reduced circuit `red` comes from in the original circuit `full`, and the
checker below compares the two.  Neither the reducer nor the certificate is trusted.

* `checkCoiProjection`: every bad literal and every constraint of `full` is kept.  Then `full` is
  safe iff `red` is (`coi_safe_iff`), so proofs and counterexamples both carry over.
* `checkCoiAbstraction`: constraints of `full` may be missing in `red`, as with EBMC's `--coi-seed`.
  Then only safety carries over (`checkCoiAbstraction_safe`): a counterexample of `red` may violate a
  constraint that was dropped.

The circuits need not match gate by gate.  A gate of `full` may be merged with another one or
simplified away, as reducers do with constants and duplicates; see `gateMatches`.  Conversely, `red`
may have several copies of a gate of `full`.  Then the certificate also names a representative of
each variable of `red` (`rep`).  The checker replaces the copies by their representatives
(`Aiger.merge`), verifies that this is an exact reduction of `red`, and compares `full` with the
result.  So the gates may correspond many-to-one in both directions.
-/

namespace VmcCheck

open VmcProto

/-- Where the parts of a reduced circuit come from. -/
structure CoiCert where
  /-- Latch `k` of the reduced circuit is latch `latch[k]` of the original one. -/
  latch : Array Nat
  /-- The same for the inputs. -/
  input : Array Nat
  /-- For each variable of the original circuit: `0` if it is outside the cone, otherwise one plus
  the literal of the reduced circuit that has the same value. -/
  lit : Array Nat
  /-- For each variable of the reduced circuit: one plus the literal of the reduced circuit that
  represents it.  Only representatives occur in `lit`.  Empty: every variable represents itself. -/
  rep : Array Nat := #[]
deriving Repr, Inhabited, DecidableEq

namespace CoiCert

/-- The entry of variable `x`. -/
def look (c : CoiCert) (x : Nat) : Nat := c.lit.getD x 0

/-- The entry of a literal: `0`, or one plus a literal of the reduced circuit. -/
def map (c : CoiCert) (l : Nat) : Nat :=
  let m := c.look (l / 2)
  if m = 0 then 0 else if l % 2 = 0 then m else neg (m - 1) + 1

/-- The original latch of latch `k`. -/
def latchAt (c : CoiCert) (k : Nat) : Nat := c.latch.getD k 0

/-- The original input of input `k`. -/
def inputAt (c : CoiCert) (k : Nat) : Nat := c.input.getD k 0

end CoiCert

/-- Literal `o` of `red` is the conjunction of its literals `a` and `b`: a gate, or a trivial
simplification.  `idx` is an untrusted table with the gate of each variable. -/
def gateMatches (red : Aiger) (idx : Array Nat) (o a b : Nat) : Bool :=
  ((a == 0 || b == 0 || a == neg b) && o == 0) ||
  ((a == b || b == 1) && o == a) ||
  (a == 1 && o == b) ||
  match red.ands[idx.getD (o / 2) 0]? with
  | some g => 2 * g.var == o && ((g.rhs0 == a && g.rhs1 == b) || (g.rhs0 == b && g.rhs1 == a))
  | none => false

/-- `place` lists distinct indices below `n`, and `inv` is its inverse. -/
def placeOk (n m : Nat) (place inv : Array Nat) : Bool :=
  place.size == m && (List.range m).all fun k =>
    decide (place.getD k 0 < n) && inv.getD (place.getD k 0) 0 == k

/-- Index `j` is in `place`. -/
def isPlaced (m : Nat) (place inv : Array Nat) (j : Nat) : Bool :=
  decide (inv.getD j 0 < m) && place.getD (inv.getD j 0) 0 == j

/-- Untrusted: the gate that defines each variable. -/
def Aiger.gateIndex (a : Aiger) : Array Nat :=
  (List.range a.ands.size).foldl
    (fun (t : Array Nat) i => t.setIfInBounds (a.ands.getD i default).var i)
    (Array.replicate (a.maxVar + 1) 0)

/-- The two circuits agree on the cone: sources, gates, reset values and next-state functions. -/
def coneOk (full red : Aiger) (c : CoiCert) (il ii idx : Array Nat) : Bool :=
  full.wf && red.wf && c.look 0 == 1 &&
  placeOk full.numLatches red.numLatches c.latch il &&
  placeOk full.numInputs red.numInputs c.input ii &&
  (List.range red.numLatches).all (fun k =>
    c.look (full.latchVar (c.latchAt k)) == 2 * red.latchVar k + 1 &&
    full.latchInit (c.latchAt k) == red.latchInit k &&
    c.map (full.latchNext (c.latchAt k)) == red.latchNext k + 1) &&
  (List.range red.numInputs).all (fun k =>
    c.look (full.inputVar (c.inputAt k)) == 2 * red.inputVar k + 1) &&
  (List.range full.numLatches).all (fun j =>
    c.look (full.latchVar j) == 0 || isPlaced red.numLatches c.latch il j) &&
  (List.range full.numInputs).all (fun j =>
    c.look (full.inputVar j) == 0 || isPlaced red.numInputs c.input ii j) &&
  full.ands.all fun g =>
    c.look g.var == 0 || (c.map g.rhs0 != 0 && c.map g.rhs1 != 0 &&
      gateMatches red idx (c.look g.var - 1) (c.map g.rhs0 - 1) (c.map g.rhs1 - 1))

/-- Every literal of `xs` maps to a member of `ys` or to the constant `const`. -/
def allKept (c : CoiCert) (const : Nat) (xs ys : List Nat) : Bool :=
  let s := Std.HashSet.ofList ys
  xs.all fun l => c.map l == const + 1 || (c.map l != 0 && s.contains (c.map l - 1))

/-- Every literal of `ys` is the image of a member of `xs` or the constant `const`. -/
def noneAdded (c : CoiCert) (const : Nat) (xs ys : List Nat) : Bool :=
  let s := Std.HashSet.ofList (xs.map c.map)
  ys.all fun l => l == const || s.contains (l + 1)

/-- The comparison for a reduction that preserves safety: every bad literal is kept, and no
constraint is added. -/
def coneSafe (full red : Aiger) (c : CoiCert) : Bool :=
  coneOk full red c (Aiger.invert full.numLatches c.latch) (Aiger.invert full.numInputs c.input)
    red.gateIndex &&
  allKept c 0 full.badLits red.badLits &&
  noneAdded c 1 full.constraints.toList red.constraints.toList

/-- What an exact reduction needs beyond `coneSafe`: every constraint is kept and no bad literal is
added. -/
def coneExact (full red : Aiger) (c : CoiCert) : Bool :=
  allKept c 1 full.constraints.toList red.constraints.toList &&
  noneAdded c 0 full.badLits red.badLits

/-- Replace every use of a variable by its representative. -/
def Aiger.merge (a : Aiger) (rep : Array Nat) : Aiger :=
  let of := fun l => (⟨#[], #[], rep, #[]⟩ : CoiCert).map l - 1
  { a with
    latches := a.latches.map fun l => { l with next := of l.next }
    outputs := a.outputs.map of
    ands := a.ands.map fun g => { g with rhs0 := of g.rhs0, rhs1 := of g.rhs1 }
    bads := a.bads.map of
    constraints := a.constraints.map of }

/-- `red.merge c.rep` as a reduction of `red`: only gates are merged. -/
def CoiCert.merging (c : CoiCert) (red : Aiger) : CoiCert :=
  { latch := Array.range red.numLatches, input := Array.range red.numInputs, lit := c.rep }

/-- The circuit that `full` is compared with. -/
def CoiCert.target (c : CoiCert) (red : Aiger) : Aiger :=
  if c.rep.isEmpty then red else red.merge c.rep

/-- Merging the copies in `red` is an exact reduction. -/
def mergeOk (red : Aiger) (c : CoiCert) : Bool :=
  c.rep.isEmpty || (coneSafe red (c.target red) (c.merging red) &&
    coneExact red (c.target red) (c.merging red))

/-- **Checker for a reduction that preserves safety.**  Every bad literal is kept, and no constraint
is added. -/
def checkCoiAbstraction (full red : Aiger) (c : CoiCert) : Bool :=
  mergeOk red c && coneSafe full (c.target red) c

/-- **Checker for an exact reduction.**  In addition, every constraint is kept and no bad literal is
added. -/
def checkCoiProjection (full red : Aiger) (c : CoiCert) : Bool :=
  checkCoiAbstraction full red c && coneExact full (c.target red) c

/-! ## Soundness -/

/-- Variable `x` of the original circuit has the value that the certificate claims. -/
def Agrees (c : CoiCert) (v u : Valuation) (x : Nat) : Prop :=
  ∀ r, c.look x = r + 1 → v x = litVal u r

theorem Agrees.lit {c : CoiCert} {v u : Valuation} {l : Nat} (h : Agrees c v u (l / 2)) {r : Nat}
    (hr : c.map l = r + 1) : litVal v l = litVal u r := by
  unfold CoiCert.map at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rename_i hm
    have hv := h (c.look (l / 2) - 1) (by omega)
    split at hr
    · rename_i hl
      have : r = c.look (l / 2) - 1 := by omega
      rw [this, ← hv, litVal, hl]; simp
    · rename_i hl
      have hl : l % 2 = 1 := by omega
      rw [← Nat.succ.inj hr, litVal_neg, ← hv, litVal, hl]; simp

theorem gateMatches_sound {red : Aiger} {u : Valuation} (hu : red.Consistent u) {idx : Array Nat}
    {o a b : Nat} (h : gateMatches red idx o a b = true) :
    litVal u o = (litVal u a && litVal u b) := by
  have h0 : litVal u 0 = false := by simp [litVal, hu.1]
  have h1 : litVal u 1 = true := by simp [litVal, hu.1]
  simp only [gateMatches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((⟨(rfl | rfl) | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) | ⟨rfl, rfl⟩) | h
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · simp
  · simp [h1]
  · simp [h1]
  · split at h
    · rename_i g hg
      have := hu.2 g (Array.mem_of_getElem? hg)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · rw [litVal_pos, this]
      · rw [litVal_pos, this, Bool.and_comm]
    · cases h

/-- A property of variables that holds for the sources and is preserved by the gates holds for every
defined variable. -/
theorem topo_induction {P : Nat → Prop} : ∀ {gs : List AndGate} {d d' : Array Bool},
    topoRun d gs = some d' → (∀ x, Defd d x → P x) →
      (∀ g ∈ gs, P (g.rhs0 / 2) → P (g.rhs1 / 2) → P g.var) → ∀ x, Defd d' x → P x
  | [], _, _, h, hd, _, x, hx => by cases h; exact hd x hx
  | g :: gs, d, d', h, hd, hg, x, hx => by
    unfold topoRun at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨h0, h1⟩, hnx⟩ := hc
      refine topo_induction h (fun y hy => ?_) (fun g' h' => hg g' (.tail _ h')) x hx
      rcases (defd_set hnx).mp hy with rfl | hy
      · exact hg g (.head _) (hd _ h0) (hd _ h1)
      · exact hd y hy
    · cases h

/-- What `coneOk` says about latch `k`. -/
structure LatchOk (full red : Aiger) (c : CoiCert) (il : Array Nat) (k : Nat) : Prop where
  lt : c.latchAt k < full.numLatches
  inv : il.getD (c.latchAt k) 0 = k
  look : c.look (full.latchVar (c.latchAt k)) = 2 * red.latchVar k + 1
  init : full.latchInit (c.latchAt k) = red.latchInit k
  next : c.map (full.latchNext (c.latchAt k)) = red.latchNext k + 1

/-- What `coneOk` says about input `k`. -/
structure InputOk (full red : Aiger) (c : CoiCert) (ii : Array Nat) (k : Nat) : Prop where
  lt : c.inputAt k < full.numInputs
  inv : ii.getD (c.inputAt k) 0 = k
  look : c.look (full.inputVar (c.inputAt k)) = 2 * red.inputVar k + 1

/-- `coneOk` as a proposition. -/
structure Cone (full red : Aiger) (c : CoiCert) (il ii idx : Array Nat) : Prop where
  fullWf : full.wf = true
  redWf : red.wf = true
  zero : c.look 0 = 1
  latch : ∀ k < red.numLatches, LatchOk full red c il k
  input : ∀ k < red.numInputs, InputOk full red c ii k
  latches : ∀ j < full.numLatches, c.look (full.latchVar j) = 0 ∨
    ∃ k < red.numLatches, c.latchAt k = j
  inputs : ∀ j < full.numInputs, c.look (full.inputVar j) = 0 ∨ ∃ k < red.numInputs, c.inputAt k = j
  gates : ∀ g ∈ full.ands, c.look g.var = 0 ∨ (c.map g.rhs0 ≠ 0 ∧ c.map g.rhs1 ≠ 0 ∧
    gateMatches red idx (c.look g.var - 1) (c.map g.rhs0 - 1) (c.map g.rhs1 - 1) = true)

theorem coneOk_spec {full red : Aiger} {c : CoiCert} {il ii idx : Array Nat}
    (h : coneOk full red c il ii idx = true) : Cone full red c il ii idx := by
  simp only [coneOk, placeOk, isPlaced, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _, h4⟩, _, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, fun k hk => ⟨(h4 k hk).1, (h4 k hk).2, (h6 k hk).1.1, (h6 k hk).1.2, (h6 k hk).2⟩,
    fun k hk => ⟨(h5 k hk).1, (h5 k hk).2, h7 k hk⟩,
    fun j hj => (h8 j hj).imp id fun h => ⟨_, h.1, h.2⟩,
    fun j hj => (h9 j hj).imp id fun h => ⟨_, h.1, h.2⟩,
    fun g hg => (h10 g hg).imp id fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section
variable {full red : Aiger} {c : CoiCert} {il ii idx : Array Nat}

/-- The part of a state that the reduced circuit keeps. -/
def CoiCert.proj (c : CoiCert) (full red : Aiger) (s : full.State) : red.State := fun k =>
  if h : c.latchAt k < full.numLatches then s ⟨_, h⟩ else false

/-- **The cone determines itself**: valuations of the two circuits that agree on the shared latches
and inputs agree on every used literal in the cone. -/
theorem Cone.agree (hc : Cone full red c il ii idx) {v u : Valuation} (hv : full.Consistent v)
    (hu : red.Consistent u) (hs : red.stateOf u = c.proj full red (full.stateOf v))
    (hi : ∀ k < red.numInputs, u (red.inputVar k) = v (full.inputVar (c.inputAt k))) :
    ∀ l ∈ full.usedLits, ∀ r, c.map l = r + 1 → litVal v l = litVal u r := by
  obtain ⟨_, src, ord, pos, d, hsrc, _, hrun, hused⟩ := Aiger.wf_spec hc.fullWf
  obtain ⟨⟨_, d0⟩, _, _, honly⟩ := Aiger.sources_spec hsrc
  refine fun l hl r hr => Agrees.lit (topo_induction (P := Agrees c v u) hrun ?_ ?_ _ (hused l hl)) hr
  · intro x hx r hr
    obtain ⟨n, rfl⟩ := honly x hx
    unfold Aiger.sourceVar at hr ⊢
    split at hr
    · rename_i hn
      simp only [hn, ite_true]
      obtain ⟨k, hk, rfl⟩ := (hc.inputs n hn).resolve_left (by omega)
      have h := (hc.input k hk).look
      rw [← hi k hk, show r = 2 * red.inputVar k by omega, litVal_pos]
    · rename_i hn
      simp only [hn, ite_false]
      split at hr
      · rename_i hn'
        simp only [hn', ite_true]
        obtain ⟨k, hk, e⟩ := (hc.latches _ hn').resolve_left (by omega)
        have h := hc.latch k hk
        have h' := h.look
        rw [e] at h'
        have := congrFun hs ⟨k, hk⟩
        simp only [Aiger.stateOf, CoiCert.proj, h.lt, dite_true] at this
        rw [show r = 2 * red.latchVar k by omega, litVal_pos, this, e]
      · rename_i hn'
        simp only [hn', ite_false]
        have := hc.zero
        rw [hv.1, show r = 0 by omega]
        simp [litVal, hu.1]
  · intro g hg h0 h1 r hr
    have hg := Aiger.ordered_mem d0 hrun hg
    obtain ⟨m0, m1, hm⟩ := (hc.gates g hg).resolve_left (by omega)
    rw [hv.2 g hg, h0.lit (r := c.map g.rhs0 - 1) (by omega),
      h1.lit (r := c.map g.rhs1 - 1) (by omega), ← gateMatches_sound hu hm]
    congr 1; omega

/-- The next states correspond. -/
theorem Cone.next (hc : Cone full red c il ii idx) {v u : Valuation}
    (ha : ∀ l ∈ full.usedLits, ∀ r, c.map l = r + 1 → litVal v l = litVal u r) :
    c.proj full red (full.nextOf v) = red.nextOf u := by
  funext k
  have h := hc.latch k k.isLt
  simp only [CoiCert.proj, h.lt, dite_true]
  exact ha _ (full.latchNext_used h.lt) _ h.next

theorem allKept_spec {const : Nat} {xs ys : List Nat} (h : allKept c const xs ys = true) :
    ∀ l ∈ xs, ∃ r, c.map l = r + 1 ∧ (r = const ∨ r ∈ ys) := by
  intro l hl
  simp only [allKept, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  rcases h l hl with h | ⟨h0, h⟩
  · exact ⟨_, h, .inl rfl⟩
  · exact ⟨c.map l - 1, by omega, .inr h⟩

theorem noneAdded_spec {const : Nat} {xs ys : List Nat} (h : noneAdded c const xs ys = true) :
    ∀ r ∈ ys, r = const ∨ ∃ l ∈ xs, c.map l = r + 1 := by
  intro r hr
  simp only [noneAdded, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at h
  exact h r hr

/-- A frame of `full` gives a frame of `red`. -/
theorem Cone.down (hc : Cone full red c il ii idx) {v : Valuation} (hv : full.Consistent v) :
    ∃ u, red.Consistent u ∧ red.stateOf u = c.proj full red (full.stateOf v) ∧
      (∀ k < red.numInputs, u (red.inputVar k) = v (full.inputVar (c.inputAt k))) ∧
      ∀ l ∈ full.usedLits, ∀ r, c.map l = r + 1 → litVal v l = litVal u r := by
  obtain ⟨u, hu, hs, hi⟩ := Aiger.wf_exists hc.redWf (c.proj full red (full.stateOf v))
    (fun k => v (full.inputVar (c.inputAt k)))
  have hi := fun k hk => congrFun hi ⟨k, hk⟩
  exact ⟨u, hu, hs, hi, hc.agree hv hu hs hi⟩

/-- A frame of `red` gives a frame of `full` in every state that projects to its state. -/
theorem Cone.up (hc : Cone full red c il ii idx) {u : Valuation} (hu : red.Consistent u)
    {t : full.State} (ht : c.proj full red t = red.stateOf u) :
    ∃ v, full.Consistent v ∧ full.stateOf v = t ∧
      (∀ k < red.numInputs, u (red.inputVar k) = v (full.inputVar (c.inputAt k))) ∧
      ∀ l ∈ full.usedLits, ∀ r, c.map l = r + 1 → litVal v l = litVal u r := by
  obtain ⟨v, hv, hs, hi⟩ := Aiger.wf_exists hc.fullWf t (fun j => u (red.inputVar (ii.getD j 0)))
  have hi : ∀ k < red.numInputs, u (red.inputVar k) = v (full.inputVar (c.inputAt k)) := by
    intro k hk
    have h := hc.input k hk
    have := congrFun hi ⟨_, h.lt⟩
    simp only [Aiger.inputOf, h.inv] at this
    exact this.symm
  exact ⟨v, hv, hs, hi, hc.agree hv hu (by rw [hs, ht]) hi⟩

/-- The values of corresponding literals agree. -/
def CoiCert.Agree (c : CoiCert) (full : Aiger) (v u : Valuation) : Prop :=
  ∀ l ∈ full.usedLits, ∀ r, c.map l = r + 1 → litVal v l = litVal u r

/-- `coneSafe` as a proposition. -/
structure ConeSafe (full red : Aiger) (c : CoiCert) (il ii idx : Array Nat) : Prop
    extends Cone full red c il ii idx where
  constr : ∀ {v u : Valuation}, red.Consistent u → c.Agree full v u → full.ConstraintsHold v →
    red.ConstraintsHold u
  bad : ∀ {v u : Valuation}, red.Consistent u → c.Agree full v u → full.BadHolds v → red.BadHolds u

/-- `coneExact` as a proposition. -/
structure ConeExact (full red : Aiger) (c : CoiCert) : Prop where
  constr : ∀ {v u : Valuation}, red.Consistent u → c.Agree full v u → red.ConstraintsHold u →
    full.ConstraintsHold v
  bad : ∀ {v u : Valuation}, red.Consistent u → c.Agree full v u → red.BadHolds u → full.BadHolds v

theorem coneSafe_spec (h : coneSafe full red c = true) : ∃ il ii idx, ConeSafe full red c il ii idx := by
  simp only [coneSafe, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hbad⟩, hcon⟩ := h
  refine ⟨_, _, _, coneOk_spec hc, fun {v u} hu ha hv r hr => ?_, fun {v u} hu ha ⟨l, hl, hlv⟩ => ?_⟩
  · rcases noneAdded_spec hcon r (Array.mem_toList_iff.mpr hr) with rfl | ⟨l, hl, hm⟩
    · simp [litVal, hu.1]
    · have hl := Array.mem_toList_iff.mp hl
      rw [← ha l (full.constraint_used hl) r hm]; exact hv l hl
  · obtain ⟨r, hr', hr''⟩ := allKept_spec hbad l hl
    have hrv := (ha l (full.bad_used hl) r hr').symm.trans hlv
    rcases hr'' with rfl | hmem
    · simp [litVal, hu.1] at hrv
    · exact ⟨r, hmem, hrv⟩

theorem coneExact_spec (h : coneExact full red c = true) : ConeExact full red c := by
  simp only [coneExact, Bool.and_eq_true] at h
  refine ⟨fun {v u} hu ha hk l hl => ?_, fun {v u} hu ha ⟨r, hr, hrv⟩ => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := allKept_spec h.1 l (Array.mem_toList_iff.mpr hl)
    rw [ha l (full.constraint_used hl) r hr]
    rcases hr' with rfl | hmem
    · simp [litVal, hu.1]
    · exact hk r (Array.mem_toList_iff.mp hmem)
  · rcases noneAdded_spec h.2 r hr with rfl | ⟨l, hl, hm⟩
    · simp [litVal, hu.1] at hrv
    · exact ⟨l, hl, (ha l (full.bad_used hl) r hm).trans hrv⟩

theorem Cone.init_down (hc : Cone full red c il ii idx) {s : full.State} (hi : full.InitState s) :
    red.InitState (c.proj full red s) := by
  intro k b hb
  have hk := hc.latch k k.isLt
  simp only [CoiCert.proj, hk.lt, dite_true]
  exact hi ⟨_, hk.lt⟩ b (hk.init.trans hb)

theorem Cone.init_up (hc : Cone full red c il ii idx) {s : red.State} (hi : red.InitState s) :
    ∃ t, c.proj full red t = s ∧ full.InitState t := by
  refine ⟨fun j => if h : il.getD j 0 < red.numLatches ∧ c.latchAt (il.getD j 0) = j then
    s ⟨_, h.1⟩ else (full.latchInit j).getD false, ?_, fun j b hb => ?_⟩
  · funext k
    have hk := hc.latch k k.isLt
    have h : il.getD (c.latchAt k) 0 < red.numLatches ∧
        c.latchAt (il.getD (c.latchAt k) 0) = c.latchAt k := by rw [hk.inv]; exact ⟨k.isLt, rfl⟩
    simp only [CoiCert.proj, hk.lt, dite_true, h, and_self]
    exact congrArg s (Fin.ext hk.inv)
  · dsimp only
    split
    · rename_i h
      refine hi ⟨_, h.1⟩ b ?_
      rw [← hb, ← (hc.latch _ h.1).init, h.2]
    · rw [hb]; rfl

/-- Every execution of `full` is one of `red`. -/
theorem ConeSafe.reach (hc : ConeSafe full red c il ii idx) :
    ∀ s, full.toTransSys.Reach s → red.toTransSys.Reach (c.proj full red s) := by
  intro s hr
  induction hr with
  | init hi => exact .init (hc.init_down hi)
  | step _ ht ih =>
    obtain ⟨v, hv, rfl, hk, rfl⟩ := ht
    obtain ⟨u, hu, hst, _, ha⟩ := hc.down hv
    exact .step ih ⟨u, hu, hst, hc.constr hu ha hk, hc.next ha⟩

theorem ConeSafe.safe (hc : ConeSafe full red c il ii idx) (hs : red.toTransSys.Safe) :
    full.toTransSys.Safe := by
  intro s hr v hv hst hk hb
  subst hst
  obtain ⟨u, hu, hst, _, ha⟩ := hc.down hv
  exact hs _ (hc.reach _ hr) u hu hst (fun _ => hc.constr hu ha (hk rfl)) (hc.bad hu ha hb)

/-- Every execution of `red` is one of `full`. -/
theorem ConeExact.reach (he : ConeExact full red c) (hc : Cone full red c il ii idx) :
    ∀ s, red.toTransSys.Reach s → ∃ t, c.proj full red t = s ∧ full.toTransSys.Reach t := by
  intro s hr
  induction hr with
  | init hi =>
    obtain ⟨t, ht, hi⟩ := hc.init_up hi
    exact ⟨t, ht, .init hi⟩
  | step _ ht ih =>
    obtain ⟨t, hts, hrt⟩ := ih
    obtain ⟨u, hu, rfl, hk, rfl⟩ := ht
    obtain ⟨v, hv, hst, _, ha⟩ := hc.up hu hts
    exact ⟨full.nextOf v, hc.next ha, .step hrt ⟨v, hv, hst, he.constr hu ha hk, rfl⟩⟩

theorem ConeExact.safe (he : ConeExact full red c) (hc : Cone full red c il ii idx)
    (hf : full.toTransSys.Safe) : red.toTransSys.Safe := by
  intro s hr u hu hst hk hb
  subst hst
  obtain ⟨t, ht, hrt⟩ := he.reach hc _ hr
  obtain ⟨v, hv, hst, _, ha⟩ := hc.up hu ht
  exact hf t hrt v hv hst (fun _ => he.constr hu ha (hk rfl)) (he.bad hu ha hb)

/-! ### Copies of gates -/

theorem Aiger.merge_numLatches (a : Aiger) (rep : Array Nat) :
    (a.merge rep).numLatches = a.numLatches := by simp [Aiger.merge, Aiger.numLatches]

theorem CoiCert.merging_latchAt {k : Nat} (h : k < red.numLatches) : (c.merging red).latchAt k = k := by
  simp [merging, latchAt, Array.getD_eq_getD_getElem?, h]

theorem CoiCert.merging_inputAt {k : Nat} (h : k < red.numInputs) : (c.merging red).inputAt k = k := by
  simp [merging, inputAt, Array.getD_eq_getD_getElem?, h]

/-- Either there are no copies, or merging them is an exact reduction. -/
theorem mergeOk_spec (h : mergeOk red c = true) : c.target red = red ∨
    ((c.target red).numLatches = red.numLatches ∧ (c.target red).numInputs = red.numInputs ∧
      ConeExact red (c.target red) (c.merging red) ∧
      ∃ il ii idx, ConeSafe red (c.target red) (c.merging red) il ii idx) := by
  simp only [mergeOk, Bool.or_eq_true, Bool.and_eq_true] at h
  by_cases he : c.rep.isEmpty = true
  · exact .inl (ite_eq_left he)
  · have h := h.resolve_left he
    refine .inr ⟨?_, ?_, coneExact_spec h.2, coneSafe_spec h.1⟩ <;> rw [CoiCert.target, ite_eq_right he]
    · exact Aiger.merge_numLatches _ _
    · rfl

theorem mergeOk_safe (h : mergeOk red c = true) :
    (c.target red).toTransSys.Safe ↔ red.toTransSys.Safe := by
  rcases mergeOk_spec h with h | ⟨_, _, he, _, _, _, hc⟩
  · rw [h]
  · exact ⟨hc.safe, he.safe hc.toCone⟩

/-! ### The checkers -/

/-- **Safety carries over** from the reduced circuit. -/
theorem checkCoiAbstraction_safe (h : checkCoiAbstraction full red c = true)
    (hs : red.toTransSys.Safe) : full.toTransSys.Safe := by
  simp only [checkCoiAbstraction, Bool.and_eq_true] at h
  obtain ⟨_, _, _, hc⟩ := coneSafe_spec h.2
  exact hc.safe ((mergeOk_safe h.1).mpr hs)

theorem checkCoiProjection_safe (h : checkCoiProjection full red c = true)
    (hs : red.toTransSys.Safe) : full.toTransSys.Safe := by
  simp only [checkCoiProjection, Bool.and_eq_true] at h
  exact checkCoiAbstraction_safe h.1 hs

/-- What an accepted exact reduction consists of. -/
theorem checkCoiProjection_spec (h : checkCoiProjection full red c = true) :
    mergeOk red c = true ∧ ConeExact full (c.target red) c ∧
      ∃ il ii idx, ConeSafe full (c.target red) c il ii idx := by
  simp only [checkCoiProjection, checkCoiAbstraction, Bool.and_eq_true] at h
  exact ⟨h.1.1, coneExact_spec h.2, coneSafe_spec h.1.2⟩

/-- **Every execution of the reduced circuit is one of the original circuit.** -/
theorem checkCoiProjection_reach (h : checkCoiProjection full red c = true) :
    ∀ s, red.toTransSys.Reach s → ∃ t, c.proj full red t = s ∧ full.toTransSys.Reach t := by
  obtain ⟨hm, he, _, _, _, hc⟩ := checkCoiProjection_spec h
  intro s hr
  rcases mergeOk_spec hm with e | ⟨hn, _, _, _, _, _, hm⟩
  · rw [e] at he hc; exact he.reach hc.toCone _ hr
  · obtain ⟨t, ht, hrt⟩ := he.reach hc.toCone _ (hm.reach _ hr)
    refine ⟨t, funext fun k => ?_, hrt⟩
    have := congrFun ht ⟨k, Nat.lt_of_lt_of_eq k.isLt hn.symm⟩
    simp only [CoiCert.proj] at this ⊢
    rw [this]
    simp [CoiCert.merging_latchAt k.isLt]

/-- **Counterexamples carry over** from the reduced circuit. -/
theorem checkCoiProjection_cex (h : checkCoiProjection full red c = true)
    (hs : ¬ red.toTransSys.Safe) : ¬ full.toTransSys.Safe := by
  obtain ⟨hm, he, _, _, _, hc⟩ := checkCoiProjection_spec h
  exact fun hf => hs ((mergeOk_safe hm).mp (he.safe hc.toCone hf))

/-- **An exact reduction is safe iff the original circuit is.** -/
theorem coi_safe_iff (h : checkCoiProjection full red c = true) :
    full.toTransSys.Safe ↔ red.toTransSys.Safe :=
  ⟨fun hf => Classical.byContradiction fun hr => checkCoiProjection_cex h hr hf,
    checkCoiProjection_safe h⟩

end
end VmcCheck
