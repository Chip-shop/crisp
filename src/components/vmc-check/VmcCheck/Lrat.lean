import VmcCheck.Lit

/-!
# Verified LRAT refutation checker

Each added clause `c` comes with *hints*: database clauses that become unit, and finally
conflicting, once `c` is assumed false (RUP).  If they yield no conflict, `c` must have the RAT
property on its first literal `p`: every live clause that contains the complement of `p` must be
refuted in the same way, after its other literals are assumed false too.  A RUP step preserves every
model of the database.  A RAT step need not, but a model of the database can be repaired by setting
`p`, so satisfiability is preserved.

Hints are found by the solver, or for DRAT proofs by an untrusted search (`VmcCheck.DratElab`).

The partial assignment is a time-stamped array, so nothing is ever undone.  Literal `l` is true iff
`marks[l]` is `base` or `cur`.  A new step raises both stamps; each RAT candidate raises only `cur`,
which forgets the previous candidate and keeps the assignment shared by all of them.
-/

namespace VmcCheck

/-- One step of a refutation.  Database indices are dense: the input clauses are
`0 .. n-1` and every `add` appends the next index. -/
inductive LratStep where
  /-- Add clause `c`, justified by propagating the clauses at `hints` in order and, for a RAT
  step, by `(i, hints)` for the candidate clauses `i` in increasing order. -/
  | add (c : Clause) (hints : List Nat) (rat : List (Nat × List Nat) := [])
  /-- Delete the clauses at these indices. -/
  | del (ids : List Nat)
deriving Repr, Inhabited, DecidableEq

/-- Time-stamped partial assignment. -/
structure Asg where
  marks : Array Nat
  base : Nat
  cur : Nat

namespace Asg

/-- The mark of literal `l`. -/
def mark (a : Asg) (l : Nat) : Nat := a.marks.getD l 0

/-- Literal `l` is assigned true. -/
def isTrue (a : Asg) (l : Nat) : Bool :=
  let m := a.mark l
  m == a.cur || m == a.base

/-- Assign literal `l` to true (a no-op out of bounds, which can only lose information). -/
def assign (a : Asg) (l : Nat) : Asg :=
  if a.isTrue l then a else { a with marks := a.marks.setIfInBounds l a.cur }

/-- Forget all assignments. -/
def fresh (a : Asg) : Asg := { a with base := a.cur + 1, cur := a.cur + 1 }

/-- Forget the assignments made since the last `fresh` or `branch`, unless `base = cur`. -/
def branch (a : Asg) : Asg := { a with cur := a.cur + 1 }

/-- No mark lies in the future. -/
def Bounded (a : Asg) : Prop := ∀ l, a.mark l ≤ a.cur

/-- `b` results from `a` by assigning literals. -/
structure Ext (a b : Asg) : Prop where
  base : b.base = a.base
  cur : b.cur = a.cur
  mark : ∀ l, b.mark l = a.mark l ∨ b.mark l = a.cur

theorem Ext.refl (a : Asg) : Ext a a := ⟨rfl, rfl, fun _ => .inl rfl⟩

theorem Ext.trans {a b c : Asg} (h : Ext a b) (h' : Ext b c) : Ext a c where
  base := h'.base.trans h.base
  cur := h'.cur.trans h.cur
  mark l := by
    rcases h'.mark l with e | e
    · rw [e]; exact h.mark l
    · exact .inr (e.trans h.cur)

theorem mark_assign {a : Asg} {l m : Nat} (h : (a.assign l).mark m ≠ a.mark m) :
    m = l ∧ (a.assign l).mark m = a.cur := by
  unfold assign at h ⊢
  split
  · rename_i ht; simp [ht] at h
  · rename_i ht
    simp only [ht, mark, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h ⊢
    by_cases e : l = m
    · subst e
      by_cases hl : l < a.marks.size
      · simp [hl]
      · simp [hl] at h
    · simp [e] at h

theorem ext_assign (a : Asg) (l : Nat) : Ext a (a.assign l) where
  base := by unfold assign; split <;> rfl
  cur := by unfold assign; split <;> rfl
  mark m := Classical.byCases .inl fun h => .inr (mark_assign h).2

theorem Bounded.ext {a b : Asg} (h : a.Bounded) (e : Ext a b) : b.Bounded := by
  intro l
  rw [e.cur]
  rcases e.mark l with e | e <;> rw [e]
  · exact h l
  · exact Nat.le_refl _

theorem Bounded.fresh {a : Asg} (h : a.Bounded) : a.fresh.Bounded :=
  fun l => Nat.le_succ_of_le (h l)

theorem Bounded.branch {a : Asg} (h : a.Bounded) : a.branch.Bounded :=
  fun l => Nat.le_succ_of_le (h l)

/-- Every literal the assignment claims true is true under `v`. -/
def Sound (a : Asg) (v : Valuation) : Prop := ∀ l, a.isTrue l = true → litVal v l = true

/-- The same for the part that survives `branch`. -/
def BaseSound (a : Asg) (v : Valuation) : Prop := ∀ l, a.mark l = a.base → litVal v l = true

theorem Bounded.fresh_sound {a : Asg} (h : a.Bounded) (v : Valuation) : a.fresh.Sound v := by
  intro l hl
  have := h l
  simp only [isTrue, Asg.fresh, mark, Bool.or_eq_true, beq_iff_eq] at hl this
  omega

theorem Sound.assign {a : Asg} {v : Valuation} (h : a.Sound v) {l : Nat}
    (hl : litVal v l = true) : (a.assign l).Sound v := by
  intro m hm
  by_cases e : (a.assign l).mark m = a.mark m
  · refine h m ?_
    simpa only [isTrue, e, (ext_assign a l).cur, (ext_assign a l).base] using hm
  · exact (mark_assign e).1 ▸ hl

theorem Sound.toBase {a : Asg} {v : Valuation} (h : a.Sound v) : a.BaseSound v :=
  fun l hl => h l (by simp [isTrue, hl])

theorem BaseSound.branch {a : Asg} {v : Valuation} (h : a.BaseSound v) (hb : a.Bounded) :
    a.branch.Sound v := by
  intro l hl
  have := hb l
  simp only [isTrue, Asg.branch, mark, Bool.or_eq_true, beq_iff_eq] at hl this
  exact h l (by simp only [mark]; omega)

/-- Work on a branch does not touch the shared part of the assignment. -/
theorem BaseSound.of_branch {a b : Asg} {v : Valuation} (h : a.BaseSound v)
    (hle : a.base ≤ a.cur) (e : Ext a.branch b) : b.BaseSound v := by
  intro l hl
  have hb : b.base = a.base := e.base
  refine h l ?_
  rcases e.mark l with e' | e'
  · exact (e'.symm.trans hl).trans hb
  · have : b.mark l = a.cur + 1 := e'
    omega

end Asg

/-- Status of a clause under a partial assignment. -/
inductive Scan where
  | conflict
  | unit (l : Nat)
  | stuck

/-- Classify a clause: all literals false, exactly one non-false literal, or neither. -/
def scan (a : Asg) : Clause → Scan
  | [] => .conflict
  | l :: ls =>
    if a.isTrue (neg l) then scan a ls
    else if ls.all (fun m => a.isTrue (neg m) || m == l) then .unit l
    else .stuck

theorem scan_conflict {a : Asg} {v : Valuation} (ha : a.Sound v) :
    ∀ {c : Clause}, scan a c = .conflict → ¬ ClauseSat v c
  | [], _ => clauseSat_nil v
  | l :: ls, h => by
    unfold scan at h
    split at h
    · rename_i hl
      have := ha _ hl
      simp only [litVal_neg, Bool.not_eq_true'] at this
      simp [this, scan_conflict ha h]
    · split at h <;> cases h

theorem scan_unit {a : Asg} {v : Valuation} (ha : a.Sound v) :
    ∀ {c : Clause} {u : Nat}, scan a c = .unit u → ClauseSat v c → litVal v u = true
  | [], _, h, _ => by cases h
  | l :: ls, u, h, hc => by
    unfold scan at h
    split at h
    · rename_i hl
      have := ha _ hl
      simp only [litVal_neg, Bool.not_eq_true'] at this
      simp only [clauseSat_cons, this, Bool.false_eq_true, false_or] at hc
      exact scan_unit ha h hc
    · split at h
      · rename_i hall
        cases h
        rcases (clauseSat_cons ..).mp hc with hc | ⟨m, hm, hv⟩
        · exact hc
        · have := List.all_eq_true.mp hall m hm
          simp only [Bool.or_eq_true, beq_iff_eq] at this
          rcases this with h1 | rfl
          · have := ha _ h1
            simp [hv] at this
          · exact hv
      · cases h

/-- Clause database, as a function; missing and deleted clauses are `none`. -/
abbrev Db := Nat → Option Clause

/-- Propagate the hinted clauses in order.  Returns `true` once one of them is conflicting. -/
def propagate (db : Db) : Asg → List Nat → Asg × Bool
  | a, [] => (a, false)
  | a, h :: hs =>
    match db h with
    | none => (a, false)
    | some c =>
      match scan a c with
      | .conflict => (a, true)
      | .unit l => propagate db (a.assign l) hs
      | .stuck => (a, false)

/-- Assume every literal of `c` false. -/
def assumeFalse : Asg → Clause → Asg
  | a, [] => a
  | a, l :: ls => assumeFalse (a.assign (neg l)) ls

theorem assumeFalse_sound {v : Valuation} :
    ∀ {c : Clause} {a : Asg}, a.Sound v → ¬ ClauseSat v c → (assumeFalse a c).Sound v
  | [], _, ha, _ => ha
  | l :: ls, a, ha, hc => by
    simp only [clauseSat_cons, not_or] at hc
    unfold assumeFalse
    exact assumeFalse_sound (ha.assign (l := neg l) (by simpa using hc.1)) hc.2

theorem assumeFalse_ext : ∀ (c : Clause) (a : Asg), a.Ext (assumeFalse a c)
  | [], a => .refl a
  | l :: c, a => (a.ext_assign (neg l)).trans (assumeFalse_ext c _)

/-- Every live database clause is satisfied by `v`. -/
def DbSat (v : Valuation) (db : Db) : Prop :=
  ∀ (i : Nat) (c : Clause), db i = some c → ClauseSat v c

theorem propagate_sound {db : Db} {v : Valuation} (hdb : DbSat v db) :
    ∀ {hs : List Nat} {a : Asg}, a.Sound v → (propagate db a hs).2 = false
  | [], _, _ => rfl
  | h :: hs, a, ha => by
    unfold propagate
    split
    · rfl
    · rename_i c hc
      have hsat := hdb _ _ hc
      split
      · rename_i hs'; exact absurd hsat (scan_conflict ha hs')
      · rename_i l hs'; exact propagate_sound hdb (ha.assign (scan_unit ha hs' hsat))
      · rfl

theorem propagate_stays_sound {db : Db} {v : Valuation} (hdb : DbSat v db) :
    ∀ {hs : List Nat} {a : Asg}, a.Sound v → (propagate db a hs).1.Sound v
  | [], _, ha => ha
  | h :: hs, a, ha => by
    unfold propagate
    split
    · exact ha
    · rename_i c hc
      split
      · exact ha
      · rename_i l hs'
        exact propagate_stays_sound hdb (ha.assign (scan_unit ha hs' (hdb _ _ hc)))
      · exact ha

theorem propagate_ext (db : Db) : ∀ (hs : List Nat) (a : Asg), a.Ext (propagate db a hs).1
  | [], a => .refl a
  | h :: hs, a => by
    unfold propagate
    split
    · exact .refl a
    · split
      · exact .refl a
      · exact (a.ext_assign _).trans (propagate_ext db hs _)
      · exact .refl a

/-! ## RAT steps -/

/-- Assume every literal of a candidate clause false, except the complemented pivot `np`.
Returns `true` if one of them is already true. -/
def assumeRest (np : Nat) : Asg → Clause → Asg × Bool
  | a, [] => (a, false)
  | a, l :: ls =>
    if l == np then assumeRest np a ls
    else if a.isTrue l then (a, true)
    else assumeRest np (a.assign (neg l)) ls

/-- `v` satisfies `d` by a literal other than `np`. -/
def SatRest (v : Valuation) (np : Nat) (d : Clause) : Prop :=
  ∃ l ∈ d, l ≠ np ∧ litVal v l = true

theorem assumeRest_sound {v : Valuation} {np : Nat} : ∀ {d : Clause} {a : Asg}, a.Sound v →
    ¬ SatRest v np d → (assumeRest np a d).1.Sound v ∧ (assumeRest np a d).2 = false
  | [], _, ha, _ => ⟨ha, rfl⟩
  | l :: ls, a, ha, hd => by
    have hls : ¬ SatRest v np ls := fun ⟨m, hm, h⟩ => hd ⟨m, .tail _ hm, h⟩
    unfold assumeRest
    split
    · exact assumeRest_sound ha hls
    · rename_i hne
      have hl : ¬ litVal v l = true := fun h => hd ⟨l, .head _, by simpa using hne, h⟩
      split
      · rename_i ht; exact absurd (ha l ht) hl
      · exact assumeRest_sound (ha.assign (l := neg l) (by simpa using hl)) hls

theorem assumeRest_ext (np : Nat) : ∀ (d : Clause) (a : Asg), a.Ext (assumeRest np a d).1
  | [], a => .refl a
  | l :: ls, a => by
    unfold assumeRest
    split
    · exact assumeRest_ext np ls a
    · split
      · exact .refl a
      · exact (a.ext_assign _).trans (assumeRest_ext np ls _)

/-- Refute one RAT candidate. -/
def ratClause (db : Db) (np : Nat) (a : Asg) (d : Clause) (hints : List Nat) : Asg × Bool :=
  match assumeRest np a.branch d with
  | (a', true) => (a', true)
  | (a', false) => propagate db a' hints

/-- The hints for candidate `i`, if they come next. -/
def hintsAt (i : Nat) : List (Nat × List Nat) → List Nat
  | (j, hs) :: _ => if j == i then hs else []
  | [] => []

/-- Check the RAT candidates among the `n` database clauses from index `i` on. -/
def ratScan (db : Db) (np : Nat) : Nat → Nat → Asg → List (Nat × List Nat) → Asg × Bool
  | 0, _, a, _ => (a, true)
  | n + 1, i, a, rat =>
    match db i with
    | none => ratScan db np n (i + 1) a rat
    | some d =>
      if d.contains np then
        let rat := rat.dropWhile (·.1 < i)
        match ratClause db np a d (hintsAt i rat) with
        | (a', true) => ratScan db np n (i + 1) a' rat
        | (a', false) => (a', false)
      else ratScan db np n (i + 1) a rat

theorem ratClause_ext (db : Db) (np : Nat) (a : Asg) (d : Clause) (hs : List Nat) :
    a.branch.Ext (ratClause db np a d hs).1 := by
  have h := assumeRest_ext np d a.branch
  unfold ratClause
  split
  · rename_i e; simpa [e] using h
  · rename_i e; rw [e] at h; exact h.trans (propagate_ext db hs _)

theorem ratClause_sound {db : Db} {v : Valuation} (hdb : DbSat v db) {np : Nat} {a : Asg}
    (ha : a.branch.Sound v) {d : Clause} {hs : List Nat}
    (h : (ratClause db np a d hs).2 = true) : SatRest v np d := by
  refine Classical.byContradiction fun hd => ?_
  have hr := assumeRest_sound ha hd
  unfold ratClause at h
  split at h
  · rename_i e; simp [e] at hr
  · rename_i e
    rw [e] at hr
    rw [propagate_sound hdb hr.1] at h
    cases h

/-- What the scan needs to know about the assignment. -/
structure ScanInv (a : Asg) (v : Valuation) : Prop where
  bounded : a.Bounded
  le : a.base ≤ a.cur
  base : a.BaseSound v

theorem ScanInv.ratClause {a : Asg} {v : Valuation} (h : ScanInv a v) (db : Db) (np : Nat)
    (d : Clause) (hs : List Nat) : ScanInv (ratClause db np a d hs).1 v := by
  have e := ratClause_ext db np a d hs
  refine ⟨h.bounded.branch.ext e, ?_, h.base.of_branch h.le e⟩
  rw [e.base, e.cur]
  exact Nat.le_succ_of_le h.le

theorem ratScan_bounded {db : Db} {np : Nat} : ∀ {n i : Nat} {a : Asg}
    {rat : List (Nat × List Nat)}, a.Bounded → (ratScan db np n i a rat).1.Bounded
  | 0, _, _, _, h => h
  | n + 1, i, a, rat, h => by
    have hr := fun d hs => h.branch.ext (ratClause_ext db np a d hs)
    unfold ratScan
    split
    · exact ratScan_bounded h
    · split
      · dsimp only
        split <;> rename_i d _ _ _ _ e <;>
          (have := hr d (hintsAt i (rat.dropWhile (·.1 < i))); rw [e] at this)
        · exact ratScan_bounded this
        · exact this
      · exact ratScan_bounded h

theorem ratScan_sound {db : Db} {v : Valuation} (hdb : DbSat v db) {np : Nat} :
    ∀ {n i : Nat} {a : Asg} {rat : List (Nat × List Nat)}, ScanInv a v →
      (ratScan db np n i a rat).2 = true →
      ∀ j d, i ≤ j → j < i + n → db j = some d → np ∈ d → SatRest v np d
  | 0, _, _, _, _, _, _, _, h1, h2, _, _ => absurd h2 (by omega)
  | n + 1, i, a, rat, ha, h, j, d, h1, h2, hj, hd => by
    have next : ∀ {a' rat'}, ScanInv a' v → (ratScan db np n (i + 1) a' rat').2 = true →
        i ≠ j → SatRest v np d := fun ha' h' hne =>
      ratScan_sound hdb ha' h' j d (by omega) (by omega) hj hd
    unfold ratScan at h
    split at h
    · rename_i hi
      refine next ha h fun e => ?_
      rw [e, hj] at hi; cases hi
    · rename_i d' hi
      split at h
      · dsimp only at h
        split at h
        · rename_i e
          by_cases hij : i = j
          · rw [hij, hj] at hi
            cases hi
            exact ratClause_sound hdb (ha.base.branch ha.bounded) (congrArg Prod.snd e)
          · have := ha.ratClause db np d' (hintsAt i (rat.dropWhile (·.1 < i)))
            rw [e] at this
            exact next this h hij
        · cases h
      · rename_i hc
        refine next ha h fun e => hc ?_
        rw [e, hj] at hi; cases hi
        simpa using hd

/-- `v` with literal `p` made true. -/
def setLit (v : Valuation) (p : Nat) : Valuation :=
  fun x => if x = p / 2 then p % 2 == 0 else v x

theorem litVal_setLit_self (v : Valuation) (p : Nat) : litVal (setLit v p) p = true := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [litVal, setLit, h]

/-- Making `p` true falsifies no literal but its complement. -/
theorem litVal_setLit {v : Valuation} {p l : Nat} (hne : l ≠ neg p) (hl : litVal v l = true) :
    litVal (setLit v p) l = true := by
  by_cases h : l / 2 = p / 2
  · have : l = p := by unfold neg at hne; split at hne <;> omega
    rw [this]; exact litVal_setLit_self v p
  · simpa [litVal, setLit, h] using hl

/-- **RAT**: a model that falsifies `p :: c` is repaired by setting `p`. -/
theorem rat_repair {db : Db} {v : Valuation} (hdb : DbSat v db) {p : Nat} {c : Clause}
    (h : ∀ i d, db i = some d → neg p ∈ d → SatRest v (neg p) d) :
    DbSat (setLit v p) db ∧ ClauseSat (setLit v p) (p :: c) := by
  refine ⟨fun i d hd => ?_, p, .head _, litVal_setLit_self v p⟩
  by_cases hm : neg p ∈ d
  · obtain ⟨l, hl, hne, hv⟩ := h i d hd hm
    exact ⟨l, hl, litVal_setLit hne hv⟩
  · obtain ⟨l, hl, hv⟩ := hdb i d hd
    exact ⟨l, hl, litVal_setLit (fun e => hm (e ▸ hl)) hv⟩

/-! ## Whole proofs -/

/-- Clause storage of the list-based checker. -/
abbrev Store := Array (Option Clause)

/-- The database held by a `Store`. -/
def Store.get (db : Store) : Db := fun i => db.getD i none

/-- Remove the clauses at `ids`. -/
def deleteAll (db : Store) (ids : List Nat) : Store :=
  ids.foldl (fun d i => d.setIfInBounds i none) db

theorem deleteAll_sat {v : Valuation} : ∀ {ids : List Nat} {db : Store}, DbSat v db.get →
    DbSat v (deleteAll db ids).get
  | [], _, h => h
  | i :: ids, db, h => by
    refine deleteAll_sat (ids := ids) ?_
    intro j c hj
    simp only [Store.get, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hj
    split at hj
    · split at hj <;> simp at hj
    · exact h j c (by simpa [Store.get, Array.getD_eq_getD_getElem?] using hj)

theorem push_sat {v : Valuation} {db : Store} {c : Clause} (hdb : DbSat v db.get)
    (hc : ClauseSat v c) : DbSat v (Store.get (db.push (some c))) := by
  intro i d hd
  simp only [Store.get, Array.getD_eq_getD_getElem?, Array.getElem?_push] at hd
  split at hd
  · simp at hd; exact hd ▸ hc
  · exact hdb i d (by simpa [Store.get, Array.getD_eq_getD_getElem?] using hd)

/-- Check that `c` may be added: RUP with `hints`, else RAT on the first literal. -/
def checkStep (db : Store) (a : Asg) (c : Clause) (hints : List Nat) (rat : List (Nat × List Nat)) :
    Asg × Bool :=
  match propagate db.get (assumeFalse a.fresh c) hints with
  | (a', true) => (a', true)
  | (a', false) =>
    match c with
    | [] => (a', false)
    | p :: _ => ratScan db.get (neg p) db.size 0 a' rat

theorem checkStep_bounded {db : Store} {a : Asg} (ha : a.Bounded) (c : Clause) (hints : List Nat)
    (rat : List (Nat × List Nat)) : (checkStep db a c hints rat).1.Bounded := by
  have h := (ha.fresh.ext (assumeFalse_ext c _)).ext (propagate_ext db.get hints _)
  unfold checkStep
  split
  · rename_i e; rw [e] at h; exact h
  · rename_i e
    rw [e] at h
    split
    · exact h
    · exact ratScan_bounded h

/-- An accepted clause preserves satisfiability. -/
theorem checkStep_sound {db : Store} {a : Asg} (ha : a.Bounded) {c : Clause} {hints : List Nat}
    {rat : List (Nat × List Nat)} (h : (checkStep db a c hints rat).2 = true) {v : Valuation}
    (hdb : DbSat v db.get) : ∃ v', DbSat v' db.get ∧ ClauseSat v' c := by
  refine Classical.byCases (fun hc : ClauseSat v c => ⟨v, hdb, hc⟩) fun hc => ?_
  have hs : (assumeFalse a.fresh c).Sound v := assumeFalse_sound (ha.fresh_sound v) hc
  have h1 := propagate_sound hdb (hs := hints) hs
  have h2 := propagate_stays_sound hdb (hs := hints) hs
  have hb := (ha.fresh.ext (assumeFalse_ext c _)).ext (propagate_ext db.get hints _)
  have he := (assumeFalse_ext c a.fresh).trans (propagate_ext db.get hints _)
  unfold checkStep at h
  split at h
  · rename_i e; rw [e] at h1; cases h1
  · rename_i a' e
    rw [e] at h2 hb he
    split at h
    · cases h
    · rename_i p c
      have hle : a'.base ≤ a'.cur := by rw [he.base, he.cur]; exact Nat.le_refl _
      refine ⟨_, rat_repair hdb fun i d hd hm =>
        ratScan_sound hdb ⟨hb, hle, h2.toBase⟩ h i d (Nat.zero_le i) ?_ hd hm⟩
      rw [Nat.zero_add]
      refine Classical.byContradiction fun hge => ?_
      rw [Store.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hd
      cases hd

/-- Run the refutation; succeeds exactly when a checked step adds the empty clause. -/
def runLrat : Store → Asg → List LratStep → Bool
  | _, _, [] => false
  | db, a, .del ids :: ps => runLrat (deleteAll db ids) a ps
  | db, a, .add c hints rat :: ps =>
    match checkStep db a c hints rat with
    | (a', true) => c.isEmpty || runLrat (db.push (some c)) a' ps
    | (_, false) => false

theorem runLrat_sound : ∀ {ps : List LratStep} {db : Store} {a : Asg}, a.Bounded →
    runLrat db a ps = true → ∀ v, ¬ DbSat v db.get
  | [], _, _, _, h, _, _ => by cases h
  | .del ids :: ps, db, a, ha, h, v, hdb => by
    unfold runLrat at h
    exact runLrat_sound ha h v (deleteAll_sat hdb)
  | .add c hints rat :: ps, db, a, ha, h, v, hdb => by
    unfold runLrat at h
    split at h
    · rename_i a' e
      have hb := checkStep_bounded (db := db) ha c hints rat
      rw [e] at hb
      obtain ⟨v', hdb', hc⟩ := checkStep_sound ha (congrArg Prod.snd e) hdb
      rcases Bool.or_eq_true .. ▸ h with h | h
      · rw [List.isEmpty_iff.mp h] at hc
        exact clauseSat_nil v' hc
      · exact runLrat_sound hb h v' (push_sat hdb' hc)
    · cases h

/-- An index bound for every literal of `f` and its complement. -/
def litBound (f : Cnf) : Nat :=
  f.foldl (fun n c => c.foldl (fun n l => max n (l + 2)) n) 0

/-- The clauses added by a proof; RAT steps may use new variables. -/
def lemmas (ps : List LratStep) : Cnf :=
  ps.filterMap fun
    | .add c .. => some c
    | .del _ => none

/-- **LRAT checker** (RUP, RAT and deletion).  Accepts when `f` contains the empty clause or the
steps derive it. -/
def checkLrat (f : Cnf) (ps : List LratStep) : Bool :=
  f.any List.isEmpty || runLrat (f.map some).toArray
    ⟨Array.replicate (max (litBound f) (litBound (lemmas ps))) 0, 0, 0⟩ ps

/-- **LRAT soundness**: an accepted refutation proves `f` unsatisfiable. -/
theorem checkLrat_sound {f : Cnf} {ps : List LratStep} (h : checkLrat f ps = true) :
    Unsat f := by
  intro v hv
  simp only [checkLrat, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, he⟩ | h
  · have := hv c hc
    rw [List.isEmpty_iff.mp he] at this
    exact clauseSat_nil v this
  · refine runLrat_sound ?_ h v ?_
    · intro l
      simp only [Asg.mark, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> simp
    · intro i c hc
      simp only [Store.get, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at hc
      cases hi : f[i]? with
      | none => simp [hi] at hc
      | some d =>
        simp [hi] at hc
        exact hc ▸ hv d (List.mem_of_getElem? hi)

end VmcCheck
