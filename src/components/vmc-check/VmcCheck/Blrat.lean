import VmcCheck.Stream
import VmcCheck.Binary

/-!
# The binary LRAT format

What the bytes of a binary LRAT proof mean, and that the checker reads them that way.

* A number `x` is stored as the AIGER variable-length number of `2 * x`, and `-x` as that of
  `2 * x + 1`; these are the *codes* below.  Every list ends with a zero.
* A step that adds a clause is the letter `a`, the number of the clause, its literals and the hints.
  A step that deletes clauses is the letter `d` and their numbers.

`binTok_sound` and `binTok_complete` say that the reader returns `n` exactly when the next bytes are
the encoding of `n`.  `checkBlrat_format` says that an accepted file really consists of proof steps up
to one that adds the empty clause, and `checkBlrat_unsat` is the soundness theorem.
-/

namespace VmcCheck
namespace Stream

/-- One step of a proof, by codes. -/
inductive Line where
  | add (id : Nat) (lits hints : List Nat)
  | del (ids : List Nat)

/-- The bytes of a list of nonzero codes, without the final zero. -/
def codes (xs : List Nat) : List UInt8 := xs.flatMap varint

/-- The bytes of a proof step. -/
def Line.bytes : Line → List UInt8
  | .add id lits hints => 97 :: (varint (2 * id) ++ (codes lits ++ 0 :: (codes hints ++ [0])))
  | .del ids => 100 :: (codes ids ++ [0])

/-- Codes of numbers other than zero. -/
def Nonzero (xs : List Nat) : Prop := ∀ x ∈ xs, 2 ≤ x

def Line.Ok : Line → Prop
  | .add _ lits hints => Nonzero lits ∧ Nonzero hints
  | .del ids => Nonzero ids

/-- `bs` starts with proof steps, followed by a step that adds the empty clause with at least the
hints `hs`. -/
def Refutes (bs : List UInt8) : Prop :=
  ∃ (ls : List Line) (id : Nat) (hs : List Nat) (tail : List UInt8), (∀ l ∈ ls, l.Ok) ∧ Nonzero hs ∧
    bs = ls.flatMap Line.bytes ++ 97 :: (varint (2 * id) ++ 0 :: (codes hs ++ tail))

/-! ## Reading one number -/

theorem rest_cons {b : ByteArray} {i : Nat} (h : i < b.size) : rest b i = b[i] :: rest b (i + 1) := by
  have h' : i < b.data.toList.length := by simpa using h
  rw [rest, List.drop_eq_getElem_cons h']; rfl

theorem rest_ne_nil {b : ByteArray} {i : Nat} (h : rest b i ≠ []) : i < b.size := by
  refine Classical.byContradiction fun hc => h (List.drop_eq_nil_of_le ?_)
  simpa using hc

theorem binTok_spec {b : ByteArray} : ∀ (fuel i acc scale len : Nat), len + fuel ≤ 255 →
    binTok b fuel i acc scale len ≠ 0 → ∃ n k, 0 < k ∧ k ≤ fuel ∧ (len ≠ 0 → n ≠ 0) ∧
      binTok b fuel i acc scale len = 256 * (acc + scale * n) + (len + k) ∧
      rest b i = varint n ++ rest b (i + k)
  | 0, _, _, _, _, _, h => absurd rfl h
  | fuel + 1, i, acc, scale, len, hl, h => by
    unfold binTok at h ⊢
    split at h
    · rename_i hi
      simp only [hi, dite_true]
      have hb : b[i].toNat < 256 := b[i].toNat_lt
      dsimp only at h ⊢
      split at h
      · rename_i hc
        split at h
        · exact absurd rfl h
        · rename_i hz
          refine ⟨b[i].toNat, 1, Nat.one_pos, by omega, fun hne h0 => hz ⟨h0, hne⟩, ?_, ?_⟩
          · simp [hc, hz]
          · rw [rest_cons hi, varint]; simp [hc]
      · rename_i hc
        obtain ⟨n, k, hk, hkf, hn, he, hr⟩ := binTok_spec fuel (i + 1) _ _ (len + 1) (by omega) h
        have hn := hn (by omega)
        refine ⟨b[i].toNat - 128 + 128 * n, k + 1, by omega, by omega, by omega, ?_, ?_⟩
        · simp only [hc, ite_false, he, Nat.mul_add, Nat.mul_assoc]; omega
        · have h1 : ¬ b[i].toNat - 128 + 128 * n < 128 := by omega
          have h2 : 128 + (b[i].toNat - 128 + 128 * n) % 128 = b[i].toNat := by omega
          have h3 : (b[i].toNat - 128 + 128 * n) / 128 = n := by omega
          rw [rest_cons hi, varint, ite_eq_right h1, h2, h3, UInt8.ofNat_toNat, hr, List.cons_append,
            show i + 1 + k = i + (k + 1) by omega]
    · exact absurd rfl h

theorem binTok_enc {b : ByteArray} : ∀ (fuel i acc scale len n : Nat) (r : List UInt8),
    n < 128 ^ fuel → (len ≠ 0 → n ≠ 0) → 0 < fuel → rest b i = varint n ++ r →
      binTok b fuel i acc scale len = 256 * (acc + scale * n) + (len + (varint n).length)
  | 0, _, _, _, _, _, _, _, _, h, _ => absurd h (Nat.lt_irrefl 0)
  | fuel + 1, i, acc, scale, len, n, r, hlt, hn, _, hr => by
    have hi : i < b.size := rest_ne_nil (by rw [hr, varint]; split <;> simp)
    rw [rest_cons hi, varint] at hr
    rw [binTok, varint]
    simp only [hi, dite_true]
    split at hr <;> rename_i hc
    · obtain ⟨h1, _⟩ := List.cons.inj hr
      have h1 : b[i].toNat = n := by rw [h1]; simp only [UInt8.toNat_ofNat']; omega
      have : ¬ (n = 0 ∧ len ≠ 0) := fun h => hn h.2 h.1
      simp [h1, hc, this]
    · obtain ⟨h1, h2⟩ := List.cons.inj hr
      have h1 : b[i].toNat = 128 + n % 128 := by rw [h1]; simp only [UInt8.toNat_ofNat']; omega
      have hlt' : n / 128 < 128 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact hlt
      have hf : 0 < fuel := by
        rcases Nat.eq_zero_or_pos fuel with rfl | h
        · simp at hlt'; omega
        · exact h
      have ih := binTok_enc fuel (i + 1) (acc + scale * (n % 128)) (scale * 128) (len + 1) (n / 128) r
        hlt' (by omega) hf h2
      have h3 : ¬ 128 + n % 128 < 128 := by omega
      have h4 : 128 + n % 128 - 128 = n % 128 := by omega
      simp only [h1, h3, h4, hc, ite_false, ih, List.length_cons]
      have : scale * 128 * (n / 128) + scale * (n % 128) = scale * n := by
        rw [Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]
      omega

/-- **Sound**: if the reader returns code `n` and length `k`, the next `k` bytes encode `n`. -/
theorem binTok_sound {b : ByteArray} {i : Nat} (h : tok false b i % 256 ≠ 0) :
    rest b i = varint (tok false b i / 256) ++ rest b (i + tok false b i % 256) := by
  simp only [tok, Bool.false_eq_true, ite_false] at h ⊢
  obtain ⟨n, k, _, hk, _, he, hr⟩ := binTok_spec (b := b) 6 i 0 1 0 (by omega) (fun h' => h (by rw [h']))
  have h1 : binTok b 6 i 0 1 0 / 256 = n := by omega
  have h2 : binTok b 6 i 0 1 0 % 256 = k := by omega
  rw [h1, h2]; exact hr

/-- **Complete**: the encoding of a code below `2 ^ 42` is read back. -/
theorem binTok_complete {b : ByteArray} {i n : Nat} {r : List UInt8} (hn : n < 2 ^ 42)
    (h : rest b i = varint n ++ r) : tok false b i = 256 * n + (varint n).length := by
  simp only [tok, Bool.false_eq_true, ite_false]
  rw [binTok_enc 6 i 0 1 0 n r (by simpa using hn) (fun h => absurd rfl h) (by omega) h]
  simp

/-! ## Reading a proof -/

theorem codes_cons (x : Nat) (xs : List Nat) : codes (x :: xs) = varint x ++ codes xs := rfl

theorem varint_zero : varint 0 = [0] := by rw [varint]; rfl

theorem codes_eat {bs bs' : List UInt8} {n : Nat} (hn : 2 ≤ n) (hr : bs = varint n ++ bs')
    {P : List UInt8 → Prop} (h : ∃ xs r, Nonzero xs ∧ bs' = codes xs ++ 0 :: r ∧ P r) :
    ∃ xs r, Nonzero xs ∧ bs = codes xs ++ 0 :: r ∧ P r := by
  obtain ⟨xs, r, hx, he, hp⟩ := h
  refine ⟨n :: xs, r, fun x hm => ?_, by rw [hr, he, codes_cons, List.append_assoc], hp⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hn
  · exact hx x hm

theorem ratGroups_format {b : ByteArray} : ∀ (fuel i : Nat) (gs : Array (Nat × Array Nat)),
    0 < (ratGroups false b fuel i gs).2 → ∃ hs r, Nonzero hs ∧ rest b i = codes hs ++ 0 :: r ∧
      r = rest b (ratGroups false b fuel i gs).2
  | 0, _, _, h => by simp [ratGroups] at h
  | fuel + 1, i, gs, h => by
    unfold ratGroups at h ⊢
    dsimp only at h ⊢
    split at h
    · simp at h
    · rename_i h0
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0
      have hr := binTok_sound h0.1
      simp only [h0.1, h0.2, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
      split at h <;> rename_i hv
      · rw [hv, varint_zero] at hr
        simp only [hv, ite_true]
        exact ⟨[], _, nofun, hr, rfl⟩
      · simp only [hv, ite_false]
        split at h <;> rename_i hv'
        · simp only [hv', ite_true]
          exact codes_eat (P := fun r => r = _) (by omega) hr (ratGroups_format fuel _ _ h)
        · simp only [hv', ite_false]
          exact codes_eat (P := fun r => r = _) (by omega) hr (ratGroups_format fuel _ _ h)

/-- What acceptance says about the bytes that are still to be read. -/
def Format (mode : Mode) (bs : List UInt8) (c : Array Nat) : Prop :=
  match mode with
  | .step | .comment => Refutes bs
  | .del => ∃ xs r, Nonzero xs ∧ bs = codes xs ++ 0 :: r ∧ Refutes r
  | .lits => ∃ xs r, Nonzero xs ∧ bs = codes xs ++ 0 :: r ∧
      ((c = #[] ∧ xs = []) ∨ ∃ hs r', Nonzero hs ∧ r = codes hs ++ 0 :: r' ∧ Refutes r')
  | .hints | .skip => c = #[] ∨ ∃ hs r', Nonzero hs ∧ bs = codes hs ++ 0 :: r' ∧ Refutes r'

theorem Refutes.cons {l : Line} (hl : l.Ok) {bs r : List UInt8} (h : Refutes r)
    (e : bs = l.bytes ++ r) : Refutes bs := by
  obtain ⟨ls, id, hs, tail, h1, h2, rfl⟩ := h
  refine ⟨l :: ls, id, hs, tail, fun x hx => ?_, h2, by simp [e]⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hl
  · exact h1 x hx

theorem run_format {b : ByteArray} (mode : Mode) (i : Nat) (db : Store)
    (marks : Array Nat) (cur : Nat) (c : Array Nat) (hm : mode ≠ .comment)
    (h : run false b mode i db marks cur c = true) : Format mode (rest b i) c := by
  generalize ht : false = text at h
  fun_induction run text b mode i db marks cur c
  all_goals subst ht
  case case3 =>
    rename_i hi x _ _ hx ih
    obtain ⟨xs, r, hxs, e, hr⟩ := ih nofun h
    refine hr.cons (l := .del xs) hxs ?_
    have := UInt8.toNat_inj.mp (show x = (100 : UInt8).toNat by simpa using hx)
    rw [rest_cons hi, this, e]; simp [Line.bytes]
  case case7 =>
    rename_i i _ _ _ _ hi x _ _ _ hx k t id j hj _ _ db' ih
    simp only [not_or] at hj
    obtain ⟨xs, r, hxs, e, hr⟩ := ih nofun h
    have hx : b[i] = 97 := UInt8.toNat_inj.mp (by simpa using hx)
    have hid : t / 256 = 2 * id := by omega
    have e : rest b i = 97 :: (varint (2 * id) ++ (codes xs ++ 0 :: r)) := by
      rw [rest_cons hi, hx, ← hid, ← e]
      exact congrArg _ (binTok_sound hj.1)
    rcases hr with ⟨_, rfl⟩ | ⟨hs, r', hhs, rfl, hr⟩
    · exact ⟨[], id, [], r, nofun, nofun, e⟩
    · refine hr.cons (l := .add id xs hs) ⟨hxs, hhs⟩ (e.trans ?_)
      simp [Line.bytes]
  case case11 =>
    rename_i hk hv ih
    have hr := binTok_sound hk
    rw [show tok false b _ / 256 = 0 from hv, varint_zero] at hr
    exact ⟨[], _, nofun, hr, (ih nofun h).imp (fun h => ⟨h, rfl⟩) id⟩
  case case13 =>
    rename_i hk hv hv' l ih
    obtain ⟨xs, r, hxs, e, hr⟩ := ih nofun h
    have hr := hr.resolve_left fun h => by simp at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hv'
    obtain ⟨ys, r, hys, e, hr⟩ := codes_eat (P := fun r => ∃ hs r', Nonzero hs ∧ r = codes hs ++ 0 :: r' ∧ Refutes r')
      (by omega) (binTok_sound hk) ⟨xs, r, hxs, e, hr⟩
    exact ⟨ys, r, hys, e, .inr hr⟩
  case case15 =>
    rename_i gs _ hj ih
    obtain ⟨hs, r, hhs, e, rfl⟩ := ratGroups_format (b := b) _ _ #[] (Nat.zero_lt_of_lt hj)
    exact .inr ⟨hs, _, hhs, e, ih nofun h⟩
  case case20 =>
    rename_i hk hv _ _ _ _ ih
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hv
    rcases Bool.or_eq_true .. ▸ h with h | h
    · exact .inl (Array.isEmpty_iff.mp h)
    · exact (ih nofun h).imp id (codes_eat (by omega) (binTok_sound hk))
  case case22 =>
    rename_i hk hv _ _ _ _ _ ih
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hv
    exact (ih nofun h).imp id (codes_eat (by omega) (binTok_sound hk))
  case case24 =>
    rename_i hk hv ih
    have hr := binTok_sound (not_or.mp hk).1
    rw [hv, varint_zero] at hr
    exact .inr ⟨[], _, nofun, hr, ih nofun h⟩
  case case25 =>
    rename_i hk hv ih
    simp only [not_or] at hk
    exact (ih nofun h).imp id (codes_eat (by omega) (binTok_sound hk.1))
  case case27 =>
    rename_i hk hv ih
    have hr := binTok_sound (not_or.mp hk).1
    rw [hv, varint_zero] at hr
    exact ⟨[], _, nofun, hr, ih nofun h⟩
  case case28 =>
    rename_i hk hv ih
    simp only [not_or] at hk
    exact codes_eat (by omega) (binTok_sound hk.1) (ih nofun h)
  all_goals first
    | (cases h; done)
    | (simp at *; done)

end Stream

/-- **Binary LRAT checker**: the bytes of a proof file against a formula. -/
def checkBlrat (f : Cnf) (b : ByteArray) : Bool := Stream.checkFile f false b

/-- **Soundness of the binary LRAT checker.** -/
theorem checkBlrat_unsat {f : Cnf} {b : ByteArray} (h : checkBlrat f b = true) : Unsat f :=
  Stream.checkFile_sound h

/-- An accepted file is a binary LRAT proof: it starts with well-formed steps, the last of which adds
the empty clause.  (No proof is needed if the formula contains the empty clause.) -/
theorem checkBlrat_format {f : Cnf} {b : ByteArray} (h : checkBlrat f b = true) :
    [] ∈ f ∨ Stream.Refutes b.data.toList := by
  simp only [checkBlrat, Stream.checkFile, Bool.or_eq_true, List.any_eq_true] at h
  refine h.imp ?_ fun h => Stream.run_format .step 0 _ _ _ _ nofun h
  rintro ⟨c, hc, he⟩
  exact List.isEmpty_iff.mp he ▸ hc

end VmcCheck
