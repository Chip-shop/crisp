import VmcCheck.Compose

/-!
# Verified checker for `N`-node compositional proofs

A certificate is a graph of module obligations.  Node `i` is a circuit `Mᵢ` placed in the top
circuit by a port map.  Its guarantee `Gᵢ` is that the bad literals of `Mᵢ` are false, its
assumptions are the constraints of `Mᵢ`.  Every assumption is discharged by guarantees of other
nodes, and each use of a guarantee is declared:

* `strictPast`: `G_d` may be used at all cycles before the current one;
* `sameCycle`: `G_d` may also be used in the current cycle, if `hop d > hop i`.

Every use therefore decreases `(t, -hop)`, which is McMillan's argument for circular
assume-guarantee reasoning.  The time part is Wave 1's `mcmillan_n_module_circular_ag_sound`; the
hop part is `mcmillan_hop_sound` below.  Hierarchical proofs are the special case without cycles.

The nodes may observe history variables (ghost counters, delayed signals) that the top circuit does
not have.  They are the latches of a monitor circuit that reads nets of the top circuit; `extend`
adds it and `extend_safe` shows that the verdict still holds for the original circuit.
-/

namespace VmcCheck

open VmcProto

/-! ## The rule -/

/-- **McMillan's rule with hops.**  Each `A j` may use every `A i` at earlier times, and those with
a larger hop at the current time. -/
theorem mcmillan_hop_sound {ι : Type _} {sys : TransSys} {A : ι → sys.State → Prop} (hop : ι → Nat)
    {B : Nat} (hB : ∀ i, hop i ≤ B)
    (hmod : ∀ j k (tr : sys.Trace k), (∀ i, TransSys.HoldsBefore tr (A i)) →
      (∀ i, hop j < hop i → A i tr.last) → A j tr.last) :
    ∀ j s, sys.Reach s → A j s := by
  refine TransSys.mcmillan_n_module_circular_ag_sound fun j k tr hb => ?_
  have : ∀ n j, B ≤ hop j + n → A j tr.last := by
    intro n
    induction n with
    | zero => exact fun j hj => hmod j k tr hb fun i hi => absurd (hB i) (by omega)
    | succ n ih => exact fun j hj => hmod j k tr hb fun i hi => ih i (by omega)
  exact this B j (by omega)

/-! ## Monitors -/

/-- A circuit that observes the top circuit; input `j` is driven by the top literal `input[j]`. -/
structure Monitor where
  circuit : Aiger
  input : Array Nat
deriving Inhabited

/-- Literal `l` of a monitor in the numbering of the extended circuit. -/
def monLit (top : Aiger) (l : Nat) : Nat := if l < 2 then l else l + 2 * top.maxVar

/-- `top` together with the latches and gates of the monitor.  Inputs, properties and constraints
are those of `top`. -/
def extend (top : Aiger) (m : Monitor) : Aiger :=
  { top with
    maxVar := top.maxVar + m.circuit.maxVar
    latches := top.latches ++ m.circuit.latches.map fun r =>
      ⟨r.var + top.maxVar, monLit top r.next, r.init⟩
    ands := top.ands ++
      ((Array.range m.circuit.numInputs).map fun j =>
        ⟨m.circuit.inputVar j + top.maxVar, m.input.getD j 0, 1⟩) ++
      m.circuit.ands.map fun g => ⟨g.var + top.maxVar, monLit top g.rhs0, monLit top g.rhs1⟩ }

section
variable {top : Aiger} {m : Monitor}

theorem extend_latch {j : Nat} (hj : j < top.numLatches) :
    (extend top m).latches.getD j default = top.latches.getD j default := by
  simp [extend, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hj]

theorem extend_numLatches : top.numLatches ≤ (extend top m).numLatches := by
  simp [extend, Aiger.numLatches]

/-- `s` is the part of the extended state `t` that belongs to `top`. -/
def Restricts (top : Aiger) (m : Monitor) (s : top.State) (t : (extend top m).State) : Prop :=
  ∀ j : Fin top.numLatches, t ⟨j, Nat.lt_of_lt_of_le j.isLt extend_numLatches⟩ = s j

/-- A consistent valuation of `top` extends to the monitor, and agrees on every used literal. -/
theorem extend_valuation (ht : top.wf = true) (he : (extend top m).wf = true)
    {s : top.State} {t : (extend top m).State} (hr : Restricts top m s t) {v : Valuation}
    (hv : top.Consistent v) (hs : top.stateOf v = s) :
    ∃ v', (extend top m).Consistent v' ∧ (extend top m).stateOf v' = t ∧
      ∀ l ∈ top.usedLits, litVal v' l = litVal v l := by
  obtain ⟨v', hc, hst, hin⟩ := Aiger.wf_exists he t (fun j => v (top.inputVar j))
  refine ⟨v', hc, hst, Aiger.wf_unique ht ⟨hc.1, fun g hg => hc.2 g ?_⟩ hv ?_ hin⟩
  · simp [extend, hg]
  · rw [hs]
    funext j
    have := congrFun hst ⟨j, Nat.lt_of_lt_of_le j.isLt extend_numLatches⟩
    simp only [Aiger.stateOf, Aiger.latchVar, extend_latch j.isLt] at this
    exact this.trans (hr j)

theorem extend_reach (ht : top.wf = true) (he : (extend top m).wf = true) :
    ∀ s, top.toTransSys.Reach s → ∃ t, Restricts top m s t ∧ (extend top m).toTransSys.Reach t := by
  intro s h
  induction h with
  | @init s hi =>
    refine ⟨fun j => if h : j.val < top.numLatches then s ⟨j, h⟩ else
      ((extend top m).latchInit j).getD false, fun j => by simp, .init fun j b hb => ?_⟩
    by_cases h : j.val < top.numLatches
    · simp only [h, dite_true]
      refine hi ⟨j, h⟩ b ?_
      simpa only [Aiger.latchInit, extend_latch h] using hb
    · simp [h, hb]
  | @step s s' _ hstep ih =>
    obtain ⟨t, hr, ht'⟩ := ih
    obtain ⟨v, hv, hs, hcon, rfl⟩ := hstep
    obtain ⟨v', hc, hst, hl⟩ := extend_valuation ht he hr hv hs
    refine ⟨(extend top m).nextOf v', fun j => ?_, .step ht' ⟨v', hc, hst, fun l h => ?_, rfl⟩⟩
    · show litVal v' ((extend top m).latchNext j) = litVal v (top.latchNext j)
      rw [← hl _ (top.latchNext_used j.isLt)]
      simp only [Aiger.latchNext, extend_latch j.isLt]
    · exact (hl l (top.constraint_used h)).trans (hcon l h)

/-- **Monitors are conservative**: safety of the extended circuit is safety of `top`. -/
theorem extend_safe (ht : top.wf = true) (he : (extend top m).wf = true)
    (h : (extend top m).toTransSys.Safe) : top.toTransSys.Safe := by
  intro s hs v hv hst hc hbad
  obtain ⟨t, hr, ht'⟩ := extend_reach (m := m) ht he s hs
  obtain ⟨v', hc', hst', hl⟩ := extend_valuation ht he hr hv hst
  refine h t ht' v' hc' hst' (fun _ l hm => (hl l (top.constraint_used hm)).trans (hc rfl l hm)) ?_
  obtain ⟨l, hm, hb⟩ := hbad
  exact ⟨l, hm, (hl l (top.bad_used hm)).trans hb⟩

end

/-! ## Certificates -/

/-- When a guarantee is used. -/
inductive DepKind where
  | strictPast
  | sameCycle
deriving Repr, DecidableEq, Inhabited

/-- A module obligation. -/
structure Node where
  /-- Used in messages only. -/
  id : String
  hop : Nat
  sub : Aiger
  map : PortMap
  /-- Nodes whose guarantees are used, by index. -/
  deps : List (Nat × DepKind)
  /-- The constraints of `sub` that are assumed in the current cycle too. -/
  now : List Nat
  /-- The guarantee as literals of the host, all true.  Proofs do not use it: it says what a blame of
  this module, or of one that depends on it, is about (`VmcCheck.Blame`). -/
  guarantee : List Nat
  cert : SafetyCert
  pfReset : UnsatProof
  pfSim : UnsatProof
  pfNow : UnsatProof
deriving Inhabited

structure NComposeCert where
  monitor : Monitor
  inv : Aiger
  pfInit : UnsatProof
  pfStep : UnsatProof
  nodes : List Node
  /-- Nodes whose guarantees imply the top property, by index. -/
  lift : List Nat
  pfLift : UnsatProof
deriving Inhabited

namespace NComposeCert

/-- The nodes with the given indices. -/
def pick (c : NComposeCert) (is : List Nat) : List Node := is.filterMap (c.nodes[·]?)

/-- All guarantees that `n` uses. -/
def deps (c : NComposeCert) (n : Node) : List Node := c.pick (n.deps.map (·.1))

/-- The guarantees that `n` uses in the current cycle. -/
def same (c : NComposeCert) (n : Node) : List Node :=
  c.pick ((n.deps.filter (·.2 = .sameCycle)).map (·.1))

/-- The circuit on which the nodes are placed. -/
def host (c : NComposeCert) (top : Aiger) : Aiger := extend top c.monitor

/-- Block size. -/
def size (c : NComposeCert) (top : Aiger) : Nat :=
  c.nodes.foldl (fun n m => max n (max m.sub.maxVar m.sub.numLatches))
    (max (c.host top).maxVar c.inv.maxVar) + 1

theorem mem_pick {c : NComposeCert} {is : List Nat} {n : Node} (h : n ∈ c.pick is) :
    n ∈ c.nodes := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

end NComposeCert

/-! ## Encoding

Blocks: `0` host circuit, `1` its invariant, `2` the node under consideration, `4` auxiliary
difference variables, `5 + k` the `k`-th node whose guarantee is used. -/

/-- The nodes `ms` are driven by the host and their guarantees hold. -/
def guarCnf (N : Nat) (top : Aiger) (ms : List Node) : Cnf :=
  ms.zipIdx.flatMap fun (m, k) =>
    driveCnf N (5 + k) top m.sub m.map ++ noneCnf N (5 + k) m.sub.badLits

/-- One host frame in which the invariant, the constraints and the guarantees of `ms` hold. -/
def hostCnf (N : Nat) (top inv : Aiger) (ms : List Node) : Cnf :=
  pathCnf N top inv 0 ++ (invCnf N inv 0 ++ (unitsCnf N 0 top.constraints.toList ++
    guarCnf N top ms))

/-- Obligation: all guarantees that `n` uses imply its assumptions, and the host steps as `n`
does. -/
def nodeSimObl (N : Nat) (top inv : Aiger) (ms : List Node) (n : Node) : Cnf :=
  hostCnf N top inv ms ++ (driveCnf N 2 top n.sub n.map ++ mismatchCnf N top n.sub n.map)

/-- Obligation: the same-cycle guarantees imply the assumptions in `n.now`. -/
def nodeNowObl (N : Nat) (top inv : Aiger) (ms : List Node) (n : Node) : Cnf :=
  hostCnf N top inv ms ++ (driveCnf N 2 top n.sub n.map ++
    [(n.sub.constraints.toList.filter n.now.contains).map fun l => neg (sh N 2 l)])

/-- Obligation: the guarantees of `ms` imply the top property. -/
def nodesLiftObl (N : Nat) (top inv : Aiger) (ms : List Node) : Cnf :=
  hostCnf N top inv ms ++ [top.badLits.map (sh N 0)]

/-! ## Soundness -/

/-- The guarantee of node `n` for one valuation of the host. -/
def Node.Holds (n : Node) (top : Aiger) (v : Valuation) : Prop :=
  ∀ u, n.map.Drives top n.sub v u → ¬ n.sub.BadHolds u

/-- The guarantee of node `n` as a state predicate: for all inputs that the host allows. -/
def Node.Guar (n : Node) (top : Aiger) (s : top.State) : Prop :=
  ∀ v, top.Consistent v → top.stateOf v = s → top.ConstraintsHold v → n.Holds top v

/-- A host frame that satisfies `hostCnf` in every node of `ms`; `u` is the content of block `2` and
`d` that of block `4`. -/
theorem host_realize {N : Nat} {top inv : Aiger} (e : EncOk N top inv) {ms : List Node}
    (hs : ∀ m ∈ ms, SubOk N top m.sub m.map) {v : Valuation} (u d : Valuation)
    (hv : top.Consistent v) (hi : InvHolds top inv (top.stateOf v)) (hc : top.ConstraintsHold v)
    (hg : ∀ m ∈ ms, m.Holds top v) :
    ∃ w vs, Rel N w vs ∧ vs 0 = v ∧ vs 2 = u ∧ vs 4 = d ∧ CnfSat w (hostCnf N top inv ms) := by
  obtain ⟨V, U, q, _, hV⟩ :=
    path_realize e.inv (singlePath (sys := top.sysIf (Aiger.sel false)) (top.stateOf v)) hv rfl
  have hW : ∀ k : Nat, ∃ x : Valuation, ∀ m, ms[k]? = some m → m.map.Drives top m.sub v x := by
    intro k
    cases h : ms[k]? with
    | none => exact ⟨v, nofun⟩
    | some m =>
      obtain ⟨x, hx⟩ :=
        PortMap.drives_exists (top := top) m.map (hs m (List.mem_of_getElem? h)).fits.1 v
      exact ⟨x, fun m' hm => by cases hm; exact hx⟩
  obtain ⟨W, hW⟩ := Classical.axiomOfChoice hW
  let vs : Nat → Valuation := fun t =>
    match t with
    | 0 => V 0
    | 1 => U 0
    | 2 => u
    | 3 => d
    | 4 => d
    | k + 5 => W k
  have hN : 0 < N := Nat.zero_lt_of_lt e.fa.2
  have hr : Rel N (fun x => vs (x / N) (x % N)) vs := by
    intro t x hx
    show vs ((x + N * t) / N) ((x + N * t) % N) = vs t x
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]
  have h0 : vs 0 0 = false := by show V 0 0 = false; rw [hV]; exact hv.1
  refine ⟨_, vs, hr, hV, rfl, rfl, ?_⟩
  rw [hostCnf, cnfSat_append, cnfSat_append, cnfSat_append, pathCnf_sat hr e,
    invCnf_sat hr e.fi, constraintsCnf_sat hr e.fa]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => absurd ht (by omega),
      fun t ht => absurd ht (by omega)⟩ <;> obtain rfl : t = 0 := by omega
    · exact q.cons 0 (Nat.le_refl 0)
    · exact q.icons 0 (Nat.le_refl 0)
    · exact q.link 0 (Nat.le_refl 0)
  · refine (q.inv_iff e.inv (Nat.le_refl 0)).mpr ?_
    rw [hV]; exact hi
  · show top.ConstraintsHold (V 0); rw [hV]; exact hc
  · rw [guarCnf, cnfSat_flatMap]
    rintro ⟨m, k⟩ hm
    have hk : ms[k]? = some m := List.mem_zipIdx_iff_getElem?.mp hm
    have hmem := List.mem_of_getElem? hk
    have hvs : vs (5 + k) = W k := by rw [Nat.add_comm]
    have h00 : vs 0 = v := hV
    simp only [cnfSat_append, driveCnf_sat hr e.fa (hs m hmem) h0, noBadCnf_sat hr (hs m hmem).fits,
      hvs, h00]
    exact ⟨hW k m hk, hg m hmem _ (hW k m hk)⟩

section
variable {N : Nat} {top inv : Aiger} (e : EncOk N top inv) {ms : List Node}
  (hs : ∀ m ∈ ms, SubOk N top m.sub m.map) {v : Valuation} (hv : top.Consistent v)
  (hi : InvHolds top inv (top.stateOf v)) (hc : top.ConstraintsHold v)
  (hg : ∀ m ∈ ms, m.Holds top v)
include e hs hv hi hc hg

/-- **Refinement**: if the guarantees that `n` uses hold, so do its assumptions, and the host step
is a step of `n`. -/
theorem nodeSimObl_sound {n : Node} (hn : SubOk N top n.sub n.map)
    (hu : Unsat (nodeSimObl N top inv ms n)) {u : Valuation} (hd : n.map.Drives top n.sub v u) :
    n.sub.ConstraintsHold u ∧ n.map.proj top n.sub (top.nextOf v) = n.sub.nextOf u := by
  refine Classical.byContradiction fun hbad => ?_
  obtain ⟨w, vs, hr, rfl, rfl, h4, hw⟩ := host_realize e hs u
    (fun k => litVal u (n.sub.latchNext k) ^^ litVal v (n.map.nextLit top k)) hv hi hc hg
  refine hu w ?_
  rw [nodeSimObl, cnfSat_append, cnfSat_append, driveCnf_sat hr e.fa hn hv.1]
  exact ⟨hw, hd, mismatchCnf_sat hr e.fa hn hv.1 (fun k => congrFun h4 k) hbad⟩

theorem nodeNowObl_sound {n : Node} (hn : SubOk N top n.sub n.map)
    (hu : Unsat (nodeNowObl N top inv ms n)) {u : Valuation} (hd : n.map.Drives top n.sub v u) :
    n.sub.NowHold n.now.contains u := by
  refine Classical.byContradiction fun hbad => ?_
  obtain ⟨w, vs, hr, rfl, rfl, _, hw⟩ := host_realize e hs u (fun _ => false) hv hi hc hg
  refine hu w ?_
  rw [nodeNowObl, cnfSat_append, cnfSat_append, driveCnf_sat hr e.fa hn hv.1, cnfSat_cons,
    someFalse_sat hr fun l hl => fits_used hn.fits
      (n.sub.constraint_used (Array.mem_toList_iff.mp (List.mem_filter.mp hl).1))]
  refine ⟨hw, hd, fun h => hbad fun l hl hnow => h l ?_, cnfSat_nil w⟩
  exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, hnow⟩

theorem nodesLiftObl_sound (hu : Unsat (nodesLiftObl N top inv ms)) : ¬ top.BadHolds v := by
  intro hbad
  obtain ⟨w, vs, hr, rfl, _, _, hw⟩ :=
    host_realize e hs (fun _ => false) (fun _ => false) hv hi hc hg
  refine hu w ?_
  rw [nodesLiftObl, cnfSat_append, cnfSat_cons,
    someClause_sat hr fun _ hl => fits_used e.fa (top.bad_used hl)]
  exact ⟨hw, hbad, cnfSat_nil w⟩

end

/-- The rule applies: every same-cycle use goes to a strictly larger hop. -/
def hopsOk (c : NComposeCert) : Bool :=
  c.nodes.all fun n => (c.same n).all fun d => decide (n.hop < d.hop)

/-- A node fits into the top circuit: the obligations that do not concern its own guarantee. -/
def checkPlacement (N : Nat) (top : Aiger) (c : NComposeCert) (n : Node) : Bool :=
  checkUnsat (resetObl N top n.sub n.map) n.pfReset &&
  checkUnsat (nodeSimObl N top c.inv (c.deps n) n) n.pfSim &&
  checkUnsat (nodeNowObl N top c.inv (c.same n) n) n.pfNow

/-- The checks for one node. -/
def checkNode (N : Nat) (top : Aiger) (c : NComposeCert) (n : Node) : Bool :=
  checkPlacement N top c n && checkSafetyCertIf n.now.contains n.sub n.cert

/-- `List.all`, one task per element. -/
def parAll {α : Type _} (f : α → Bool) (l : List α) : Bool :=
  (l.map fun x => Task.spawn fun _ => f x).all Task.get

theorem parAll_eq {α : Type _} (f : α → Bool) (l : List α) : parAll f l = l.all f := by
  simp only [parAll, List.all_map, Function.comp_def]; rfl

/-- The argument is correct, except that `check` decides what to check for each node. -/
def checkArgument (check : Nat → Aiger → Node → Bool) (top : Aiger) (c : NComposeCert) : Bool :=
  let N := c.size top
  let host := c.host top
  top.wf && certOk host c.inv && c.nodes.all (fun n => n.sub.wf && n.map.ok host n.sub) &&
  hopsOk c && checkInvariant N host c.inv c.pfInit c.pfStep && parAll (check N host) c.nodes &&
  checkUnsat (nodesLiftObl N host c.inv (c.pick c.lift)) c.pfLift

/-- **Checker for `N`-node compositional certificates.** -/
def checkNComposeCert (top : Aiger) (c : NComposeCert) : Bool :=
  checkArgument (fun N host => checkNode N host c) top c

/-- The same without the proofs of the guarantees. -/
def checkGlue (top : Aiger) (c : NComposeCert) : Bool :=
  checkArgument (fun N host => checkPlacement N host c) top c

theorem foldl_max_le {α : Type _} (f : α → Nat) : ∀ (l : List α) (b : Nat),
    b ≤ l.foldl (fun n x => max n (f x)) b ∧ ∀ x ∈ l, f x ≤ l.foldl (fun n x => max n (f x)) b
  | [], b => ⟨Nat.le_refl b, nofun⟩
  | x :: l, b => by
    obtain ⟨h1, h2⟩ := foldl_max_le f l (max b (f x))
    refine ⟨by simp only [List.foldl_cons]; omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [List.foldl_cons]; omega
    · exact h2 y hy

/-- One step of McMillan's argument: a node's guarantee holds now if all guarantees held before and
those with a larger hop hold now. -/
theorem checkPlacement_sound {N : Nat} {top : Aiger} {c : NComposeCert} (e : EncOk N top c.inv)
    (halways : ∀ s, top.toTransSys.Reach s → InvHolds top c.inv s)
    (hs : ∀ m ∈ c.nodes, SubOk N top m.sub m.map) {n : Node} (hn : n ∈ c.nodes)
    (h : checkPlacement N top c n = true)
    (hsafe : (n.sub.sysIf n.now.contains).Safe) {k : Nat} (tr : top.toTransSys.Trace k)
    (hb : ∀ m ∈ c.nodes, TransSys.HoldsBefore tr (m.Guar top))
    (hsame : ∀ m ∈ c.same n, m.Guar top tr.last) : n.Guar top tr.last := by
  simp only [checkPlacement, Bool.and_eq_true] at h
  obtain ⟨⟨hreset, hsim⟩, hnow⟩ := h
  have hsim' : TransSys.SimulatesOnSource top.toTransSys (n.sub.sysIf n.now.contains)
      (n.map.proj top n.sub) (fun s => (∀ m ∈ c.nodes, m.Guar top s) ∧ InvHolds top c.inv s) := by
    refine ⟨fun s hi => resetObl_sound e.fa (checkUnsat_sound hreset) s hi, ?_⟩
    rintro s s' ⟨v, hv, rfl, hc, rfl⟩ ⟨hg, hi⟩
    obtain ⟨u, hd⟩ := PortMap.drives_exists (top := top) n.map (hs n hn).fits.1 v
    obtain ⟨h1, h2⟩ := nodeSimObl_sound e (fun m hm => hs m (NComposeCert.mem_pick hm)) hv hi hc
      (fun m hm => hg m (NComposeCert.mem_pick hm) v hv rfl hc) (hs n hn) (checkUnsat_sound hsim) hd
    exact ⟨u, hd.cons, hd.state, h1, h2⟩
  have hreach := (TransSys.traceProjectOnSource hsim' tr fun i =>
    ⟨fun m hm => hb m hm i, halways _ (tr.reach_at i.castSucc)⟩).reach_last
  intro v hv hst hc u hd
  have hi := halways _ tr.reach_last
  rw [← hst] at hi
  refine hsafe _ hreach u hd.cons ?_ ?_
  · rw [hd.state, hst]; rfl
  · exact nodeNowObl_sound e (fun m hm => hs m (NComposeCert.mem_pick hm)) hv hi hc
      (fun m hm => hsame m hm v hv hst hc) (hs n hn) (checkUnsat_sound hnow) hd

/-- **The argument is sound**: if every node fits and meets its contract, the top circuit is safe.
Uses Wave 1's `mcmillan_n_module_circular_ag_sound`. -/
theorem checkArgument_sound {check : Nat → Aiger → Node → Bool} {top : Aiger} {c : NComposeCert}
    (h : checkArgument check top c = true)
    (hcheck : ∀ N host n, check N host n = true → checkPlacement N host c n = true)
    (hsafe : ∀ n ∈ c.nodes, (n.sub.sysIf n.now.contains).Safe) : top.toTransSys.Safe := by
  simp only [checkArgument, parAll_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨htop, hcert⟩, hok⟩, hhops⟩, hinv⟩, hnodes⟩, hlift⟩ := h
  have e0 := certOk_enc hcert
  have hsz := foldl_max_le (fun m : Node => max m.sub.maxVar m.sub.numLatches) c.nodes
    (max (c.host top).maxVar c.inv.maxVar)
  have e : EncOk (c.size top) (c.host top) c.inv :=
    ⟨⟨e0.fa.1, by unfold NComposeCert.size; omega⟩, ⟨e0.fi.1, by unfold NComposeCert.size; omega⟩,
      e0.inv⟩
  have hs : ∀ m ∈ c.nodes, SubOk (c.size top) (c.host top) m.sub m.map := by
    intro m hm
    have h1 := hsz.2 m hm
    exact ⟨⟨(hok m hm).1, by unfold NComposeCert.size; omega⟩, by unfold NComposeCert.size; omega,
      (hok m hm).2⟩
  have halways := checkInvariant_always e hinv
  have hG := mcmillan_hop_sound (sys := (c.host top).toTransSys)
    (A := fun n : {n // n ∈ c.nodes} => n.1.Guar (c.host top)) (fun n => n.1.hop)
    (fun n => (foldl_max_le Node.hop c.nodes 0).2 n.1 n.2) fun n k tr hb hsame =>
      checkPlacement_sound e halways hs n.2 (hcheck _ _ _ (hnodes n.1 n.2)) (hsafe n.1 n.2) tr (fun m hm => hb ⟨m, hm⟩) fun m hm => by
        have := hhops
        simp only [hopsOk, List.all_eq_true, decide_eq_true_eq] at this
        exact hsame ⟨m, NComposeCert.mem_pick hm⟩ (this n.1 n.2 m hm)
  refine extend_safe htop e.fa.1 fun s hs' v hv hst hc => ?_
  subst hst
  exact nodesLiftObl_sound e (fun m hm => hs m (NComposeCert.mem_pick hm)) hv (halways _ hs') (hc rfl)
    (fun m hm => hG ⟨m, NComposeCert.mem_pick hm⟩ _ hs' v hv rfl (hc rfl)) (checkUnsat_sound hlift)

/-- **End-to-end soundness of `N`-node compositional certificates.** -/
theorem checkNComposeCert_sound {top : Aiger} {c : NComposeCert}
    (h : checkNComposeCert top c = true) : top.toTransSys.Safe := by
  refine checkArgument_sound h (fun _ _ _ h => ?_) fun n hn => ?_
  · exact (Bool.and_eq_true .. ▸ h : _ ∧ _).1
  · simp only [checkNComposeCert, checkArgument, parAll_eq, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.2 n hn
    simp only [checkNode, Bool.and_eq_true] at this
    exact checkSafetyCertIf_sound this.2

/-- **If the glue is right, a failure has a culprit**: when the top circuit is unsafe although every
node fits, some node violates its contract. -/
theorem checkGlue_culprit {top : Aiger} {c : NComposeCert} (h : checkGlue top c = true)
    (hs : ¬ top.toTransSys.Safe) : ∃ n ∈ c.nodes, ¬ (n.sub.sysIf n.now.contains).Safe := by
  refine Classical.byContradiction fun hn => hs (checkArgument_sound h (fun _ _ _ h => h) ?_)
  exact fun n hm => Classical.byContradiction fun hc => hn ⟨n, hm, hc⟩

end VmcCheck
