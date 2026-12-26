import VmcCheck.Lrat

/-!
# Streaming LRAT checker

`Stream.run` checks an LRAT proof while it reads the file, one number per iteration.  It never builds
the proof in memory: the live clauses and the current assignment are its whole state.  Binary and
text proofs run through the same loop and differ only in how a number is read.

The reader needs no trust.  `run_sound` holds for whatever numbers it returns, because each one is
only used as a claim that the loop checks.  `VmcCheck.Blrat` proves separately that the binary reader
decodes the format correctly.
-/

namespace VmcCheck

/-- The complement of a literal as a bit operation, which the compiler uses in place of `neg`. -/
def negBit (l : Nat) : Nat := l ^^^ 1

@[csimp] theorem neg_eq_negBit : @neg = @negBit := by
  funext l
  have h1 : (l ^^^ 1) / 2 = l / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (l ^^^ 1) % 2 = (l % 2 + 1) % 2 := by
    have := @Nat.testBit_xor l 1 0
    simp only [Nat.testBit_zero] at this
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with h' | h' <;> simp_all
  unfold neg negBit
  split <;> omega

namespace Stream

/-! ## Reading numbers

A reader returns `256 * code + length`, or `0` if there is no number.  The code of a number is `0` for
`0`, `2 * x` for `x` and `2 * x + 1` for `-x`; the length counts the bytes read.  Returning one small
number avoids an allocation for each number of the proof. -/

/-- Reads a number of the binary format at byte `i`.  Numbers with superfluous groups are refused. -/
def binTok (b : ByteArray) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, i, acc, scale, len =>
    if h : i < b.size then
      let c := b[i].toNat
      if c < 128 then
        if c = 0 ∧ len ≠ 0 then 0 else 256 * (acc + scale * c) + (len + 1)
      else binTok b fuel (i + 1) (acc + scale * (c - 128)) (scale * 128) (len + 1)
    else 0

def isBlank (c : Nat) : Bool := c == 32 || c == 10 || c == 13 || c == 9

/-- Reads a decimal number at byte `i`, after blanks.  `sign` is `1` after a minus sign and `open_`
is set after the first digit. -/
def textTok (b : ByteArray) : Nat → Nat → Nat → Nat → Nat → Bool → Nat
  | 0, _, _, _, _, _ => 0
  | fuel + 1, i, len, sign, acc, open_ =>
    let stop := if !open_ then 0 else if acc = 0 then len else 256 * (2 * acc + sign) + len
    if h : i < b.size then
      let c := b[i].toNat
      if 48 ≤ c ∧ c ≤ 57 then textTok b fuel (i + 1) (len + 1) sign (10 * acc + (c - 48)) true
      else if open_ then stop
      else if isBlank c then textTok b fuel (i + 1) (len + 1) sign acc false
      else if c = 45 then textTok b fuel (i + 1) (len + 1) 1 acc false
      else 0
    else stop

@[inline] def tok (text : Bool) (b : ByteArray) (i : Nat) : Nat :=
  if text then textTok b 250 i 0 0 0 false else binTok b 6 i 0 1 0

/-! ## State -/

/-- The clauses by their number in the proof.  An empty entry is unused or deleted. -/
abbrev Store := Array (Array Nat)

/-- The database held by a store. -/
def get (db : Store) : Db := fun i =>
  let c := db.getD i #[]
  if c.isEmpty then none else some c.toList

/-- Make room for the literals below `n`. -/
def grow (marks : Array Nat) (n : Nat) : Array Nat :=
  if n ≤ marks.size then marks else marks ++ Array.replicate (max marks.size n) 0

/-- Classify the literals of `c` from index `i` on: `0` if all are false, `l + 2` if `l` is the only
other literal, `1` if there are more.  `u` is the result for the literals before `i`. -/
def scan (marks : Array Nat) (cur : Nat) (c : Array Nat) (i u : Nat) : Nat :=
  if h : i < c.size then
    let l := c[i]
    if marks.getD (neg l) 0 == cur then scan marks cur c (i + 1) u
    else if u == 0 then scan marks cur c (i + 1) (l + 2)
    else if u == l + 2 then scan marks cur c (i + 1) u
    else 1
  else u

/-- Reads the hints of a RAT step from byte `i` on.  Returns the hint groups and the next position. -/
def ratGroups (text : Bool) (b : ByteArray) : Nat → Nat → Array (Nat × Array Nat) →
    List (Nat × List Nat) × Nat
  | 0, _, _ => ([], 0)
  | fuel + 1, i, gs =>
    let t := tok text b i
    let v := t / 256
    if t % 256 = 0 || v = 1 then ([], 0)
    else if v = 0 then
      (((gs.qsort fun x y => x.1 < y.1).map fun g => (g.1, g.2.toList)).toList, i + t % 256)
    else if v % 2 = 1 then ratGroups text b fuel (i + t % 256) (gs.push (v / 2, #[]))
    else ratGroups text b fuel (i + t % 256) (gs.modify (gs.size - 1) fun g => (g.1, g.2.push (v / 2)))

/-- What the next number of the file means. -/
inductive Mode where
  /-- The start of a proof step. -/
  | step
  /-- A comment line of a text proof. -/
  | comment
  /-- A literal of the clause to be added. -/
  | lits
  /-- A hint. -/
  | hints
  /-- A hint after the conflict, which is not needed. -/
  | skip
  /-- The number of a clause to be deleted. -/
  | del
deriving DecidableEq

/-- Literals are smaller than this, which bounds the memory a proof can request. -/
def maxLit : Nat := 2 ^ 28

/-- Largest gap in the numbering of the clauses. -/
def maxGap : Nat := 2 ^ 24

/-- Where the number of the clause to be added starts; a binary step has a tag before it. -/
def idPos (text : Bool) (i : Nat) : Nat := if text then i else i + 1

/-- **The checker loop.**  Literal `l` is assumed or implied iff `marks[l] = cur`; `c` is the clause
to be added.  Returns `true` once a checked step has derived the empty clause. -/
def run (text : Bool) (b : ByteArray) (mode : Mode) (i : Nat) (db : Store) (marks : Array Nat)
    (cur : Nat) (c : Array Nat) : Bool :=
  if hi : i < b.size then
    match mode with
    | .step =>
      let x := b[i].toNat
      if text && isBlank x then run text b .step (i + 1) db marks cur c
      else if text && x == 99 then run text b .comment (i + 1) db marks cur c
      else if !text && x == 100 then run text b .del (i + 1) db marks cur c
      else if !text && x != 97 then false
      else
        let k := idPos text i
        let t := tok text b k
        let id := t / 512
        let j := k + t % 256
        if hj : t % 256 = 0 ∨ j ≤ i ∨ t / 256 % 2 = 1 then false
        else if text && b.size > j + 1 && b.get! j == 32 && b.get! (j + 1) == 100 then
          run text b .del (j + 2) db marks cur c
        else if db.size ≤ id && id ≤ db.size + maxGap then
          let db := if id = db.size then db else db ++ Array.replicate (id - db.size) #[]
          run text b .lits j db marks (cur + 1) #[]
        else false
    | .comment => run text b (if b[i] == 10 then .step else .comment) (i + 1) db marks cur c
    | .lits =>
      let t := tok text b i
      let v := t / 256
      if hj : t % 256 = 0 then false
      else if v = 0 then run text b .hints (i + t % 256) db marks cur c
      else if v = 1 || maxLit ≤ v then false
      else
        let l := v - 2
        run text b .lits (i + t % 256) db ((grow marks (l + 2)).setIfInBounds (neg l) cur) cur (c.push l)
    | .hints =>
      let t := tok text b i
      let v := t / 256
      if hj : t % 256 = 0 then false
      else if v = 0 || v % 2 = 1 then
        if hc : 0 < c.size then
          let gs := ratGroups text b (b.size + 1) i #[]
          match ratScan (get db) (neg c[0]) db.size 0 ⟨marks, cur, cur⟩ gs.1 with
          | (a, true) => if hj : i < gs.2 then run text b .step gs.2 (db.push c) a.marks a.cur #[] else false
          | (_, false) => false
        else false
      else
        let d := db.getD (v / 2) #[]
        if d.isEmpty then false
        else
          let r := scan marks cur d 0 0
          if r = 0 then c.isEmpty || run text b .skip (i + t % 256) db marks cur c
          else if r = 1 then false
          else run text b .hints (i + t % 256) db (marks.setIfInBounds (r - 2) cur) cur c
    | .skip =>
      let t := tok text b i
      if hj : t % 256 = 0 ∨ t / 256 = 1 then false
      else if t / 256 = 0 then run text b .step (i + t % 256) (db.push c) marks cur #[]
      else run text b .skip (i + t % 256) db marks cur c
    | .del =>
      let t := tok text b i
      if hj : t % 256 = 0 ∨ t / 256 % 2 = 1 then false
      else if t / 256 = 0 then run text b .step (i + t % 256) db marks cur c
      else run text b .del (i + t % 256) (db.setIfInBounds (t / 512) #[]) marks cur c
  else false
termination_by b.size - i
decreasing_by all_goals (
  simp_wf
  first
  | omega
  | (apply Nat.sub_lt_sub_left <;> assumption; done)
  | (simp +zetaDelta only at *; omega))

/-! ## Soundness -/

/-- Every marked literal is true under `v`. -/
def Marked (marks : Array Nat) (cur : Nat) (v : Valuation) : Prop :=
  ∀ l, marks.getD l 0 = cur → litVal v l = true

/-- No mark lies in the future. -/
def Bounded (marks : Array Nat) (cur : Nat) : Prop := ∀ l, marks.getD l 0 ≤ cur

theorem getD_set (marks : Array Nat) (l cur m : Nat) :
    (marks.setIfInBounds l cur).getD m 0 = marks.getD m 0 ∨
      m = l ∧ (marks.setIfInBounds l cur).getD m 0 = cur := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : l = m
  · subst h
    by_cases hl : l < marks.size <;> simp [hl]
  · simp [h]

theorem Bounded.set {marks : Array Nat} {cur : Nat} (h : Bounded marks cur) (l : Nat) :
    Bounded (marks.setIfInBounds l cur) cur := by
  intro m
  rcases getD_set marks l cur m with e | ⟨_, e⟩ <;> rw [e]
  · exact h m
  · exact Nat.le_refl _

theorem Marked.set {marks : Array Nat} {cur : Nat} {v : Valuation} (h : Marked marks cur v) {l : Nat}
    (hl : litVal v l = true) : Marked (marks.setIfInBounds l cur) cur v := by
  intro m hm
  rcases getD_set marks l cur m with e | ⟨e, _⟩
  · exact h m (e ▸ hm)
  · exact e ▸ hl

theorem getD_grow (marks : Array Nat) (n l : Nat) : (grow marks n).getD l 0 = marks.getD l 0 := by
  unfold grow
  split
  · rfl
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
    split
    · rfl
    · rename_i h
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
      split <;> rfl

theorem Bounded.grow {marks : Array Nat} {cur : Nat} (h : Bounded marks cur) (n : Nat) :
    Bounded (Stream.grow marks n) cur := fun l => by rw [getD_grow]; exact h l

theorem Marked.grow {marks : Array Nat} {cur : Nat} {v : Valuation} (h : Marked marks cur v)
    (n : Nat) : Marked (Stream.grow marks n) cur v := fun l hl => h l (by rwa [getD_grow] at hl)

theorem Bounded.next {marks : Array Nat} {cur : Nat} (h : Bounded marks cur) :
    Bounded marks (cur + 1) := fun l => Nat.le_succ_of_le (h l)

theorem Bounded.next_marked {marks : Array Nat} {cur : Nat} (h : Bounded marks cur) (v : Valuation) :
    Marked marks (cur + 1) v := fun l hl => absurd (h l) (by omega)

/-- What `scan` says about a valuation that satisfies the clause. -/
theorem scan_spec {marks : Array Nat} {cur : Nat} {v : Valuation} (hm : Marked marks cur v)
    {c : Array Nat} (i u : Nat)
    (h : (∃ j, ∃ hj : j < c.size, i ≤ j ∧ litVal v c[j] = true) ∨ (u ≠ 0 ∧ litVal v (u - 2) = true)) :
    scan marks cur c i u ≠ 0 ∧
      (scan marks cur c i u ≠ 1 → litVal v (scan marks cur c i u - 2) = true) := by
  unfold scan
  split
  · rename_i hi
    have next : litVal v c[i] ≠ true →
        (∃ j, ∃ hj : j < c.size, i + 1 ≤ j ∧ litVal v c[j] = true) ∨
          (u ≠ 0 ∧ litVal v (u - 2) = true) := by
      intro hne
      refine h.imp ?_ id
      rintro ⟨j, hj, hij, hv⟩
      refine ⟨j, hj, Nat.lt_of_le_of_ne hij ?_, hv⟩
      rintro rfl; exact hne hv
    dsimp only
    split
    · rename_i hf
      have := hm _ (beq_iff_eq.mp hf)
      exact scan_spec hm (i + 1) u (next (by simpa using this))
    · split
      · refine scan_spec hm (i + 1) _ ?_
        rename_i hu
        by_cases hv : litVal v c[i] = true
        · exact .inr ⟨by omega, by simpa using hv⟩
        · refine .inl ((next hv).resolve_right fun hx => hx.1 (beq_iff_eq.mp hu))
      · split
        · rename_i hu
          have hu := beq_iff_eq.mp hu
          refine scan_spec hm (i + 1) u ?_
          by_cases hv : litVal v c[i] = true
          · exact .inr ⟨by omega, by rw [hu]; simpa using hv⟩
          · exact next hv
        · simp
  · rename_i hi
    rcases h with ⟨j, hj, hij, _⟩ | h
    · omega
    · exact ⟨h.1, fun _ => h.2⟩
termination_by c.size - i

theorem get_push {db : Store} {v : Valuation} {c : Array Nat} (h : DbSat v (get db))
    (hc : ClauseSat v c.toList) : DbSat v (get (db.push c)) := by
  intro i d hd
  simp only [get, Array.getD_eq_getD_getElem?, Array.getElem?_push] at hd
  split at hd
  · simp only [Option.getD_some] at hd
    split at hd <;> cases hd
    exact hc
  · exact h i d (by simpa only [get, Array.getD_eq_getD_getElem?] using hd)

theorem get_delete {db : Store} {v : Valuation} (h : DbSat v (get db)) (j : Nat) :
    DbSat v (get (db.setIfInBounds j #[])) := by
  intro i d hd
  simp only [get, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hd
  split at hd
  · split at hd <;> simp at hd
  · exact h i d (by simpa only [get, Array.getD_eq_getD_getElem?] using hd)

theorem get_pad {db : Store} {v : Valuation} (h : DbSat v (get db)) (n : Nat) :
    DbSat v (get (db ++ Array.replicate n #[])) := by
  intro i d hd
  simp only [get, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate] at hd
  split at hd
  · exact h i d (by simpa only [get, Array.getD_eq_getD_getElem?] using hd)
  · split at hd <;> simp at hd

/-- What acceptance from a given state means. -/
def Claim (mode : Mode) (db : Store) (marks : Array Nat) (cur : Nat) (c : Array Nat) : Prop :=
  match mode with
  | .step | .comment | .del => ∀ v, ¬ DbSat v (get db)
  | .lits | .hints => ∀ v, DbSat v (get db) → ¬ (ClauseSat v c.toList ∨ Marked marks cur v)
  | .skip => ∀ v, DbSat v (get db) → ¬ ClauseSat v c.toList

theorem run_sound {text : Bool} {b : ByteArray} (mode : Mode) (i : Nat) (db : Store)
    (marks : Array Nat) (cur : Nat) (c : Array Nat) (hb : Bounded marks cur)
    (h : run text b mode i db marks cur c = true) : Claim mode db marks cur c := by
  fun_induction run text b mode i db marks cur c
  case case7 =>
    rename_i db' ih
    intro v hv
    refine ih hb.next h v ?_ (.inr (hb.next_marked v))
    simp only [db']
    split
    · exact hv
    · exact get_pad hv _
  case case9 =>
    rename_i ih
    have := ih hb h
    split at this <;> exact this
  case case13 =>
    rename_i l ih
    intro v hv hor
    refine ih ((hb.grow (l + 2)).set (neg l)) h v hv ?_
    by_cases hl : litVal v l = true
    · exact .inl ⟨l, by simp, hl⟩
    · rcases hor with ⟨m, hm, hmv⟩ | hor
      · exact .inl ⟨m, by simp [Array.mem_toList_iff.mp hm], hmv⟩
      · exact .inr ((hor.grow _).set (by simpa using hl))
  case case15 =>
    rename_i db marks cur c _ _ _ _ _ hc gs a hscan _ ih
    have hbd : (⟨marks, cur, cur⟩ : Asg).Bounded := hb
    have hba := ratScan_bounded (db := get db) (np := neg c[0]) (n := db.size) (i := 0) (rat := gs.1) hbd
    rw [hscan] at hba
    have ih := ih hba h
    intro v hv hor
    rcases hor with hsat | hor
    · exact ih v (get_push hv hsat)
    · have hrep := rat_repair (c := c.toList.tail) (p := c[0]) hv fun i d hd hm =>
        ratScan_sound hv (n := db.size) (i := 0) (a := ⟨marks, cur, cur⟩) (rat := gs.1)
          ⟨hbd, Nat.le_refl _, hor⟩ (by rw [hscan]) i d (Nat.zero_le i) (by
            rw [Nat.zero_add]
            refine Classical.byContradiction fun hge => ?_
            simp [get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hd) hd hm
      refine ih _ (get_push hrep.1 ?_)
      have : c[0] :: c.toList.tail = c.toList := by
        cases h' : c.toList with
        | nil => simp [Array.toList_eq_nil_iff.mp h'] at hc
        | cons x xs =>
          have : c[0] = c.toList[0]'(by simp [h']) := by simp
          simp [this, h']
      exact this ▸ hrep.2
  case case20 =>
    rename_i db marks cur c _ _ v0 _ _ d hd r hr ih
    intro v hv hor
    have hds : ClauseSat v d.toList := hv (v0 / 2) d.toList (by simp only [get]; rw [ite_eq_right hd])
    have hcs : ClauseSat v c.toList := by
      refine hor.resolve_right fun hm => ?_
      obtain ⟨l, hl, hlv⟩ := hds
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hl)
      exact (scan_spec hm 0 0 (.inl ⟨j, hj, Nat.zero_le j, hlv⟩)).1 hr
    rcases Bool.or_eq_true .. ▸ h with h | h
    · obtain ⟨l, hl, _⟩ := hcs
      simp [Array.isEmpty_iff.mp h] at hl
    · exact ih hb h v hv hcs
  case case22 =>
    rename_i db marks cur c _ _ v0 _ _ d hd r _ hr ih
    intro v hv hor
    refine ih (hb.set _) h v hv (hor.imp id fun hm => hm.set ?_)
    obtain ⟨l, hl, hlv⟩ := hv (v0 / 2) d.toList (by simp only [get]; rw [ite_eq_right hd])
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hl)
    exact (scan_spec hm 0 0 (.inl ⟨j, hj, Nat.zero_le j, hlv⟩)).2 hr
  case case24 =>
    rename_i ih
    exact fun v hv hc => ih hb h v (get_push hv hc)
  case case28 =>
    rename_i ih
    exact fun v hv => ih hb h v (get_delete hv _)
  all_goals first
    | (cases h; done)
    | (rename_i ih; exact ih hb h)

/-- One mark, initially unset, per literal of the formula.  Added clauses can make more room. -/
def freshMarks (f : Cnf) : Array Nat :=
  Array.replicate (min maxLit (f.foldl (fun n c => c.foldl (fun n l => max n (l + 2)) n) 0)) 0

/-- **Streaming LRAT checker.** -/
def checkFile (f : Cnf) (text : Bool) (b : ByteArray) : Bool :=
  f.any List.isEmpty ||
    run text b .step 0 (#[#[]] ++ (f.map List.toArray).toArray) (freshMarks f) 0 #[]

/-- **Soundness of the streaming checker**, for any file content. -/
theorem checkFile_sound {f : Cnf} {text : Bool} {b : ByteArray} (h : checkFile f text b = true) :
    Unsat f := by
  intro v hv
  simp only [checkFile, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, he⟩ | h
  · have := hv c hc
    rw [List.isEmpty_iff.mp he] at this
    exact clauseSat_nil v this
  · refine run_sound .step 0 _ _ 0 #[] (fun l => ?_) h v fun i d hd => ?_
    · simp only [freshMarks, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> simp
    simp only [get, Array.getD_eq_getD_getElem?, Array.getElem?_append] at hd
    split at hd
    · rename_i hi
      obtain rfl : i = 0 := by simpa using hi
      simp at hd
    · split at hd
      · cases hd
      · cases hd
        cases hi : f[i - 1]? with
        | none => simp_all
        | some e => simpa [hi] using hv e (List.mem_of_getElem? hi)

end Stream
end VmcCheck
