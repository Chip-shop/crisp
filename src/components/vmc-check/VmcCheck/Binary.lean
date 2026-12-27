import VmcCheck.Aiger

/-!
# Binary AIGER 1.9

`IsAig bytes a` says what it means for a file to contain circuit `a`: the bytes are the ones the
format prescribes for `a`, followed by an optional symbol table and comments.  It is written as an
encoder, so it does not mention parsing.

* `parseAig_sound`: a parsed circuit satisfies `IsAig`.  Decoding is an untrusted search; its result
  is encoded again and compared with the file byte by byte.
* `isAig_unique`: a file contains at most one circuit, so there is nothing else the file could mean.

The result is the same `Aiger` structure that the ASCII parser produces, so the semantics
`Aiger.toTransSys` and every certificate theorem apply unchanged.
-/

namespace VmcCheck

/-! ## The format -/

/-- ASCII decimal digits of `n`. -/
def decimal (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (48 + n)] else decimal (n / 10) ++ [UInt8.ofNat (48 + n % 10)]

/-- A text line of numbers separated by single blanks. -/
def numLine : List Nat → List UInt8
  | [] => [10]
  | [n] => decimal n ++ [10]
  | n :: ns => decimal n ++ 32 :: numLine ns

/-- AIGER's variable-length number: groups of 7 bits, least significant first; the top bit of a
byte says that more groups follow. -/
def varint (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: varint (n / 128)

namespace Aiger

/-- The header numbers `M I L O A B C J F`. -/
def header (a : Aiger) : List Nat :=
  [a.maxVar, a.inputs.size, a.latches.size, a.outputs.size, a.ands.size, a.bads.size,
    a.constraints.size, a.justice.size, a.fairness.size]

/-- The literals written in decimal notation. -/
def textLits (a : Aiger) : List Nat :=
  a.latches.toList.map Latch.next ++ a.outputs.toList ++ a.bads.toList ++ a.constraints.toList ++
    a.justice.toList.flatMap Array.toList ++ a.fairness.toList

/-- What the binary format leaves implicit: inputs, latches and gates are numbered consecutively
in this order, and the operands of a gate are ordered and smaller than the gate.  All other literals
belong to one of these variables. -/
structure Canonical (a : Aiger) : Prop where
  maxVar : a.maxVar = a.inputs.size + a.latches.size + a.ands.size
  inputs : a.inputs.toList = List.range' 1 a.inputs.size
  latches : a.latches.toList.map Latch.var = List.range' (a.inputs.size + 1) a.latches.size
  ands : a.ands.toList.map AndGate.var =
    List.range' (a.inputs.size + a.latches.size + 1) a.ands.size
  ordered : ∀ g ∈ a.ands.toList, g.rhs0 < 2 * g.var ∧ g.rhs1 ≤ g.rhs0
  range : ∀ l ∈ a.textLits, l / 2 ≤ a.maxVar

/-- The two conditions on every gate and on every literal are decided with `List.all`, which runs
as a loop.  The library's instance for `∀ x ∈ l, p x` calls itself once per element, and a circuit
with tens of millions of gates then needs more stack than a thread has. -/
instance (a : Aiger) : Decidable a.Canonical :=
  decidable_of_iff (a.maxVar = a.inputs.size + a.latches.size + a.ands.size ∧
      a.inputs.toList = List.range' 1 a.inputs.size ∧
      a.latches.toList.map Latch.var = List.range' (a.inputs.size + 1) a.latches.size ∧
      a.ands.toList.map AndGate.var =
        List.range' (a.inputs.size + a.latches.size + 1) a.ands.size ∧
      (a.ands.toList.all fun g => decide (g.rhs0 < 2 * g.var ∧ g.rhs1 ≤ g.rhs0)) = true ∧
      (a.textLits.all fun l => decide (l / 2 ≤ a.maxVar)) = true)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4,
        fun g hg => of_decide_eq_true (List.all_eq_true.mp h5 g hg),
        fun l hl => of_decide_eq_true (List.all_eq_true.mp h6 l hl)⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4,
        List.all_eq_true.mpr fun g hg => decide_eq_true (h5 g hg),
        List.all_eq_true.mpr fun l hl => decide_eq_true (h6 l hl)⟩⟩

end Aiger

/-- The line of a latch: next-state literal and reset value.  A reset value of `0` may be left
out; `z` says whether it is written. -/
def latchLine (l : Latch) (z : Bool) : List UInt8 :=
  numLine (l.next :: match l.init with
    | some false => if z then [0] else []
    | some true => [1]
    | none => [2 * l.var])

/-- The two differences that represent a gate. -/
def gateBytes (g : AndGate) : List UInt8 :=
  varint (2 * g.var - g.rhs0) ++ varint (g.rhs0 - g.rhs1)

/-- One literal per line. -/
def litLines (ls : List Nat) : List UInt8 := ls.flatMap fun l => numLine [l]

/-- The bytes of circuit `a`.  `fields` is the number of header fields written, `zs` holds a flag
for every latch, see `latchLine`. -/
def aigBytes (a : Aiger) (fields : Nat) (zs : List Bool) : List UInt8 :=
  [97, 105, 103, 32] ++ (numLine (a.header.take fields) ++
  ((a.latches.toList.zip zs).flatMap (fun (l, z) => latchLine l z) ++
  (litLines a.outputs.toList ++ (litLines a.bads.toList ++ (litLines a.constraints.toList ++
  (litLines (a.justice.toList.map Array.size) ++
  (litLines (a.justice.toList.flatMap Array.toList) ++ (litLines a.fairness.toList ++
  a.ands.toList.flatMap gateBytes))))))))

def isDigit (c : UInt8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The first two bytes of what follows the gates: nothing, the line `c` that starts the comments,
or a symbol such as `i0`. -/
def tailOk : List UInt8 → Bool
  | [] => true
  | [x, y] => (x == 99 && y == 10) || ("ilobcjf".toUTF8.data.contains x && isDigit y)
  | _ => false

/-- **The binary AIGER 1.9 format**: `bytes` is a file that contains circuit `a`. -/
def IsAig (bytes : ByteArray) (a : Aiger) : Prop :=
  a.Canonical ∧ ∃ (fields : Nat) (zs : List Bool) (tail : List UInt8),
    5 ≤ fields ∧ (∀ n ∈ a.header.drop fields, n = 0) ∧ zs.length = a.latches.size ∧
    tailOk (tail.take 2) = true ∧ bytes.data.toList = aigBytes a fields zs ++ tail

/-! ## A file contains at most one circuit -/

/-- `f` is uniquely decodable: no matter what follows, it can be read back. -/
def Readable {α : Type} (f : α → List UInt8) (P : α → Prop) : Prop :=
  ∀ x y r s, P x → P y → f x ++ r = f y ++ s → x = y ∧ r = s

theorem flatMap_inj {α : Type} {f : α → List UInt8} {P : α → Prop} (hf : Readable f P) :
    ∀ {xs ys : List α} {r s : List UInt8}, xs.length = ys.length → (∀ x ∈ xs, P x) →
      (∀ y ∈ ys, P y) → xs.flatMap f ++ r = ys.flatMap f ++ s → xs = ys ∧ r = s
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | x :: xs, y :: ys, r, s, hl, hx, hy, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := hf _ _ _ _ (hx _ (.head _)) (hy _ (.head _)) h
    obtain ⟨rfl, h2⟩ := flatMap_inj hf (by simpa using hl) (fun z hz => hx z (.tail _ hz))
      (fun z hz => hy z (.tail _ hz)) h1
    exact ⟨rfl, h2⟩

theorem toNat_digit {n : Nat} (h : n < 10) : (UInt8.ofNat (48 + n)).toNat = 48 + n := by
  simp only [UInt8.toNat_ofNat']; omega

theorem decimal_digits (n : Nat) : ∀ c ∈ decimal n, isDigit c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd : ∀ m < 10, isDigit (UInt8.ofNat (48 + m)) = true := fun m hm => by
      simp only [isDigit, toNat_digit hm, Bool.and_eq_true, decide_eq_true_eq]; omega
    unfold decimal
    split
    · simpa using hd n ‹_›
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih _ (by omega) c hc
      · rw [List.mem_singleton.mp hc]; exact hd _ (Nat.mod_lt _ (by omega))

/-- Value of a digit string. -/
def digitsVal (ds : List UInt8) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

theorem digitsVal_decimal (n : Nat) : digitsVal (decimal n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decimal
    split
    · simp only [digitsVal, List.foldl_cons, List.foldl_nil, toNat_digit ‹_›]; omega
    · have := ih (n / 10) (by omega)
      simp only [digitsVal, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
      rw [this, toNat_digit (Nat.mod_lt _ (by omega))]; omega

theorem decimal_inj {m n : Nat} {x y : UInt8} {r s : List UInt8} (hx : isDigit x = false)
    (hy : isDigit y = false) (h : decimal m ++ x :: r = decimal n ++ y :: s) :
    m = n ∧ x :: r = y :: s := by
  have key : ∀ (k : Nat) {z : UInt8} (t : List UInt8), isDigit z = false →
      (decimal k ++ z :: t).takeWhile isDigit = decimal k := fun k z t hz => by
    rw [List.takeWhile_append_of_pos (decimal_digits k)]; simp [hz]
  have he : decimal m = decimal n := by rw [← key m r hx, h, key n s hy]
  refine ⟨by rw [← digitsVal_decimal m, he, digitsVal_decimal], ?_⟩
  rw [he] at h
  exact List.append_cancel_left h

theorem decimal_ne_nil (n : Nat) : ∃ c cs, decimal n = c :: cs ∧ isDigit c = true := by
  have hd := decimal_digits n
  cases h : decimal n with
  | nil =>
    have := congrArg List.length h
    unfold decimal at this
    split at this <;> simp at this
  | cons c cs => exact ⟨c, cs, rfl, hd c (h ▸ .head _)⟩

theorem numLine_inj : ∀ {ns ms : List Nat} {r s : List UInt8},
    numLine ns ++ r = numLine ms ++ s → ns = ms ∧ r = s
  | [], [], _, _, h => ⟨rfl, by simpa [numLine] using h⟩
  | [], m :: ms, r, s, h => by
    obtain ⟨c, cs, e, hc⟩ := decimal_ne_nil m
    cases ms <;> simp only [numLine, e, List.cons_append] at h <;>
      (rw [← (List.cons.inj h).1] at hc; cases hc)
  | n :: ns, [], r, s, h => by
    obtain ⟨c, cs, e, hc⟩ := decimal_ne_nil n
    cases ns <;> simp only [numLine, e, List.cons_append] at h <;>
      (rw [(List.cons.inj h).1] at hc; cases hc)
  | [n], [m], r, s, h => by
    simp only [numLine, List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨rfl, h1⟩ := decimal_inj rfl rfl h
    exact ⟨rfl, (List.cons.inj h1).2⟩
  | [n], m :: m' :: ms, r, s, h => by
    simp only [numLine, List.append_assoc, List.cons_append, List.nil_append] at h
    have := (List.cons.inj (decimal_inj rfl rfl h).2).1
    exact absurd this (by decide)
  | n :: n' :: ns, [m], r, s, h => by
    simp only [numLine, List.append_assoc, List.cons_append, List.nil_append] at h
    have := (List.cons.inj (decimal_inj rfl rfl h).2).1
    exact absurd this (by decide)
  | n :: n' :: ns, m :: m' :: ms, r, s, h => by
    simp only [numLine, List.append_assoc, List.cons_append] at h
    obtain ⟨rfl, h1⟩ := decimal_inj rfl rfl h
    obtain ⟨e, h2⟩ := numLine_inj (List.cons.inj h1).2
    exact ⟨by rw [e], h2⟩

theorem varint_inj {m n : Nat} {r s : List UInt8} (h : varint m ++ r = varint n ++ s) :
    m = n ∧ r = s := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    have small : ∀ {k}, k < 128 → (UInt8.ofNat k).toNat = k := fun hk => by
      simp only [UInt8.toNat_ofNat']; omega
    have big : ∀ k, (UInt8.ofNat (128 + k % 128)).toNat = 128 + k % 128 := fun k => by
      simp only [UInt8.toNat_ofNat']; omega
    unfold varint at h
    split at h <;> split at h <;> rename_i h1 h2 <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h <;>
      have e := congrArg UInt8.toNat h.1
    · rw [small h1, small h2] at e; exact ⟨e, h.2⟩
    · rw [small h1, big] at e; omega
    · rw [big, small h2] at e; omega
    · rw [big, big] at e
      obtain ⟨e', h⟩ := ih (m / 128) (by omega) h.2
      exact ⟨by omega, h⟩

theorem litLines_inj {xs ys : List Nat} {r s : List UInt8} (hl : xs.length = ys.length)
    (h : litLines xs ++ r = litLines ys ++ s) : xs = ys ∧ r = s :=
  flatMap_inj (P := fun _ => True)
    (fun _ _ _ _ _ _ h => have ⟨e, h⟩ := numLine_inj h; ⟨(List.cons.inj e).1, h⟩) hl
    (fun _ _ => trivial) (fun _ _ => trivial) h

theorem latchLine_inj {l m : Latch} {z y : Bool} {r s : List UInt8} (hv : l.var = m.var)
    (hp : 0 < l.var) (h : latchLine l z ++ r = latchLine m y ++ s) : l = m ∧ r = s := by
  obtain ⟨e, h⟩ := numLine_inj h
  refine ⟨?_, h⟩
  obtain ⟨v, n, i⟩ := l
  obtain ⟨v', n', i'⟩ := m
  cases hv
  obtain ⟨rfl, e⟩ := List.cons.inj e
  have : i = i' := by
    simp only at hp e
    rcases i with _ | _ | _ <;> rcases i' with _ | _ | _ <;> cases z <;> cases y <;>
      simp at e ⊢ <;> omega
  rw [this]

theorem latchLines_inj : ∀ {ls ms : List Latch} {zs ys : List Bool} {r s : List UInt8},
    ls.map Latch.var = ms.map Latch.var → (∀ l ∈ ls, 0 < l.var) →
    zs.length = ls.length → ys.length = ms.length →
    (ls.zip zs).flatMap (fun (l, z) => latchLine l z) ++ r =
      (ms.zip ys).flatMap (fun (l, z) => latchLine l z) ++ s → ls = ms ∧ r = s
  | [], [], _, _, _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, _, _, h, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | l :: ls, m :: ms, z :: zs, y :: ys, r, s, hv, hp, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.flatMap_cons,
      List.append_assoc] at hv h
    obtain ⟨rfl, h3⟩ := latchLine_inj hv.1 (hp _ (.head _)) h
    obtain ⟨rfl, h4⟩ := latchLines_inj hv.2 (fun l hl => hp l (.tail _ hl)) (by simpa using h1)
      (by simpa using h2) h3
    exact ⟨rfl, h4⟩

theorem gates_inj : ∀ {gs hs : List AndGate} {r s : List UInt8},
    gs.map AndGate.var = hs.map AndGate.var →
    (∀ g ∈ gs, g.rhs0 < 2 * g.var ∧ g.rhs1 ≤ g.rhs0) →
    (∀ g ∈ hs, g.rhs0 < 2 * g.var ∧ g.rhs1 ≤ g.rhs0) →
    gs.flatMap gateBytes ++ r = hs.flatMap gateBytes ++ s → gs = hs
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | ⟨v, x, y⟩ :: gs, ⟨v', x', y'⟩ :: hs, r, s, hv, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq, List.flatMap_cons, gateBytes,
      List.append_assoc] at hv h
    obtain ⟨rfl, hv⟩ := hv
    obtain ⟨e1, h3⟩ := varint_inj h
    obtain ⟨e2, h4⟩ := varint_inj h3
    have b1 := h1 _ (.head _)
    have b2 := h2 _ (.head _)
    simp only at b1 b2
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    rw [gates_inj hv (fun g hg => h1 g (.tail _ hg)) (fun g hg => h2 g (.tail _ hg)) h4]

theorem flatten_inj : ∀ {xs ys : List (Array Nat)}, xs.map Array.size = ys.map Array.size →
    xs.flatMap Array.toList = ys.flatMap Array.toList → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, e => by
    simp only [List.map_cons, List.cons.injEq, List.flatMap_cons] at h e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simpa using h.1)
    rw [Array.toList_inj.mp e1, flatten_inj h.2 e2]

/-- A header is determined by its nonzero prefix. -/
theorem header_eq {h h' : List Nat} (hl : h.length = h'.length) {m n : Nat}
    (hm : ∀ x ∈ h.drop m, x = 0) (hn : ∀ x ∈ h'.drop n, x = 0) (e : h.take m = h'.take n) :
    h = h' := by
  rw [← List.take_append_drop m h, ← List.take_append_drop n h', e,
    List.eq_replicate_of_mem hm, List.eq_replicate_of_mem hn]
  have := congrArg List.length e
  simp only [List.length_take, List.length_drop] at this ⊢
  congr 2; omega

/-- **A file contains at most one circuit.** -/
theorem isAig_unique {bytes : ByteArray} {a b : Aiger} (ha : IsAig bytes a) (hb : IsAig bytes b) :
    a = b := by
  obtain ⟨ca, m, zs, t, _, hm, hz, _, ea⟩ := ha
  obtain ⟨cb, n, ys, u, _, hn, hy, _, eb⟩ := hb
  rw [ea] at eb
  simp only [aigBytes, List.append_assoc] at eb
  obtain ⟨hh, eb⟩ := numLine_inj (List.append_cancel_left eb)
  have hh := header_eq (by simp [Aiger.header]) hm hn hh
  simp only [Aiger.header, List.cons.injEq, and_true] at hh
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hh
  obtain ⟨e1, eb⟩ := latchLines_inj (by rw [ca.latches, cb.latches, h2, h3]) (fun l hl => by
    have : l.var ∈ a.latches.toList.map Latch.var := List.mem_map.mpr ⟨l, hl, rfl⟩
    rw [ca.latches, List.mem_range'_1] at this; omega) (by simpa using hz) (by simpa using hy) eb
  obtain ⟨e2, eb⟩ := litLines_inj (by simpa using h4) eb
  obtain ⟨e3, eb⟩ := litLines_inj (by simpa using h6) eb
  obtain ⟨e4, eb⟩ := litLines_inj (by simpa using h7) eb
  obtain ⟨e5, eb⟩ := litLines_inj (by simpa using h8) eb
  have hs : (a.justice.toList.flatMap Array.toList).length =
      (b.justice.toList.flatMap Array.toList).length := by
    have : ∀ j : List (Array Nat),
        (j.flatMap Array.toList).length = (j.map Array.size).sum := fun j => by
      simp [List.length_flatMap]
    rw [this, this, e5]
  obtain ⟨e6, eb⟩ := litLines_inj hs eb
  obtain ⟨e7, eb⟩ := litLines_inj (by simpa using h9) eb
  have e8 := gates_inj (by rw [ca.ands, cb.ands, h2, h3, h5]) ca.ordered cb.ordered eb
  have e9 := ca.inputs.trans ((by rw [h2] : _ = _).trans cb.inputs.symm)
  have e6 := flatten_inj e5 e6
  cases a; cases b
  simp only [Array.toList_inj] at *
  simp only [*]

/-! ## Comparing a file with an encoding -/

/-- The bytes of `b` from position `i` on. -/
abbrev rest (b : ByteArray) (i : Nat) : List UInt8 := b.data.toList.drop i

/-- Byte `i`.  (`b.data` would copy the file.) -/
def byte? (b : ByteArray) (i : Nat) : Option UInt8 := if h : i < b.size then some b[i] else none

theorem byte?_eq (b : ByteArray) (i : Nat) : byte? b i = (rest b i).head? := by
  unfold byte? rest
  split
  · rename_i h
    have h' : i < b.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons h']; rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem take_two (b : ByteArray) (i : Nat) :
    (rest b i).take 2 = (byte? b i).toList ++ (byte? b (i + 1)).toList := by
  have : rest b (i + 1) = (rest b i).tail := by simp [rest, List.tail_drop]
  rw [byte?_eq, byte?_eq, this]
  rcases rest b i with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rfl

/-- If the bytes at position `i` are `xs`, the position after them. -/
def eat (b : ByteArray) : List UInt8 → Nat → Option Nat
  | [], i => some i
  | x :: xs, i => if h : i < b.size then if b[i] == x then eat b xs (i + 1) else none else none

theorem eat_spec {b : ByteArray} : ∀ {xs : List UInt8} {i j : Nat}, eat b xs i = some j →
    rest b i = xs ++ rest b j
  | [], _, _, h => by cases h; rfl
  | x :: xs, i, j, h => by
    unfold eat at h
    split at h
    · rename_i hi
      split at h
      · rename_i hx
        have hi' : i < b.data.toList.length := by simpa using hi
        rw [rest, List.drop_eq_getElem_cons hi', List.cons_append, ← eat_spec h]
        congr 1
        exact beq_iff_eq.mp hx
      · cases h
    · cases h

/-- `eat` for a sequence of pieces. -/
def eatAll {α : Type} (b : ByteArray) (f : α → List UInt8) : List α → Nat → Option Nat
  | [], i => some i
  | x :: xs, i =>
    match eat b (f x) i with
    | some j => eatAll b f xs j
    | none => none

theorem eatAll_spec {α : Type} {b : ByteArray} {f : α → List UInt8} : ∀ {xs : List α} {i j : Nat},
    eatAll b f xs i = some j → rest b i = xs.flatMap f ++ rest b j
  | [], _, _, h => by cases h; rfl
  | x :: xs, i, j, h => by
    unfold eatAll at h
    split at h
    · rw [eat_spec ‹_›, eatAll_spec h, List.flatMap_cons, List.append_assoc]
    · cases h

/-- Compare the file with `aigBytes a fields zs`; the position after the gates. -/
def eatAig (b : ByteArray) (a : Aiger) (fields : Nat) (zs : List Bool) : Option Nat := do
  let lits := fun (ls : List Nat) => eatAll b (fun l => numLine [l]) ls
  let i ← eat b [97, 105, 103, 32] 0
  let i ← eat b (numLine (a.header.take fields)) i
  let i ← eatAll b (fun (l, z) => latchLine l z) (a.latches.toList.zip zs) i
  let i ← lits a.outputs.toList i
  let i ← lits a.bads.toList i
  let i ← lits a.constraints.toList i
  let i ← lits (a.justice.toList.map Array.size) i
  let i ← lits (a.justice.toList.flatMap Array.toList) i
  let i ← lits a.fairness.toList i
  eatAll b gateBytes a.ands.toList i

theorem eatAig_spec {b : ByteArray} {a : Aiger} {fields : Nat} {zs : List Bool} {j : Nat}
    (h : eatAig b a fields zs = some j) : b.data.toList = aigBytes a fields zs ++ rest b j := by
  simp only [eatAig, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i1, h1, i2, h2, i3, h3, i4, h4, i5, h5, i6, h6, i7, h7, i8, h8, i9, h9, h⟩ := h
  have := eat_spec h1
  rw [rest, List.drop_zero] at this
  rw [this, eat_spec h2, eatAll_spec h3, eatAll_spec h4, eatAll_spec h5, eatAll_spec h6,
    eatAll_spec h7, eatAll_spec h8, eatAll_spec h9, eatAll_spec h]
  simp only [aigBytes, litLines, List.append_assoc]

/-! ## Decoding (untrusted) -/

namespace Decode

/-- Reads from a position in a file. -/
abbrev Reader := ReaderT ByteArray (StateT Nat (Except String))

partial def digits (b : ByteArray) (i n : Nat) : Nat × Nat :=
  if h : i < b.size then
    if isDigit b[i] then digits b (i + 1) (10 * n + (b[i].toNat - 48)) else (n, i)
  else (n, i)

/-- A number in decimal notation. -/
def number : Reader Nat := fun b i =>
  let (n, j) := digits b i 0
  if i = j then .error s!"number expected at byte {i}" else .ok (n, j)

/-- The rest of a line of numbers. -/
partial def numbers (acc : List Nat := []) : Reader (List Nat) := do
  let acc := (← number) :: acc
  let i ← modifyGet fun i => (i, i + 1)
  match byte? (← read) i with
  | some 32 => numbers acc
  | some 10 => return acc.reverse
  | _ => throw s!"end of line expected at byte {i}"

partial def delta (b : ByteArray) (i n scale : Nat) : Except String (Nat × Nat) :=
  if h : i < b.size then
    let c := b[i].toNat
    if c < 128 then .ok (n + c * scale, i + 1)
    else delta b (i + 1) (n + (c - 128) * scale) (128 * scale)
  else .error "the file ends inside a number"

def repeatM {α : Type} (n : Nat) (x : Reader α) : Reader (Array α) := do
  let mut xs := #[]
  for _ in [0:n] do xs := xs.push (← x)
  return xs

/-- The circuit, the number of header fields, and the flags of `latchLine`. -/
def circuit : Reader (Aiger × Nat × List Bool) := do
  set 4
  let hd ← numbers
  unless 5 ≤ hd.length && hd.length ≤ 9 do throw "bad AIGER header"
  let field := fun i => hd.getD i 0
  let (I, L, A) := (field 1, field 2, field 4)
  -- inputs take no space in the file, so nothing else bounds their number
  unless field 0 == I + L + A && field 0 < 2 ^ 31 do throw "bad AIGER header"
  let mut latches : Array Latch := #[]
  let mut zs : Array Bool := #[]
  for j in [0:L] do
    let var := I + j + 1
    let (next, reset) ← match ← numbers with
      | [n] => do zs := zs.push false; pure (n, 0)
      | [n, r] => do zs := zs.push true; pure (n, r)
      | _ => throw s!"bad line for latch {j}"
    let init ← if reset == 0 then pure (some false) else if reset == 1 then pure (some true)
      else if reset == 2 * var then pure none else throw s!"bad reset value for latch {j}"
    latches := latches.push { var, next, init }
  let lits := fun n => repeatM n do
    let [l] ← numbers | throw "one literal per line expected"
    return l
  let outputs ← lits (field 3)
  let bads ← lits (field 5)
  let constraints ← lits (field 6)
  let sizes ← lits (field 7)
  let mut justice := #[]
  for n in sizes do justice := justice.push (← lits n)
  let fairness ← lits (field 8)
  let mut ands : Array AndGate := #[]
  for i in [0:A] do
    let var := I + L + i + 1
    let (d0, p) ← delta (← read) (← getThe Nat) 0 1
    let (d1, p) ← delta (← read) p 0 1
    set p
    unless 0 < d0 && d0 ≤ 2 * var && d1 ≤ 2 * var - d0 do throw s!"bad operands for gate {i}"
    ands := ands.push { var, rhs0 := 2 * var - d0, rhs1 := 2 * var - d0 - d1 }
  return ({ maxVar := field 0, inputs := (Array.range I).map (· + 1), latches, outputs, ands, bads,
            constraints, justice, fairness }, hd.length, zs.toList)

end Decode

/-- Parse a binary AIGER file: decode it, then compare it with the encoding of the result. -/
def parseAig (bytes : ByteArray) : Except String Aiger := do
  let ((a, fields, zs), _) ← (Decode.circuit bytes).run 0
  match eatAig bytes a fields zs with
  | some j =>
    if a.Canonical ∧ 5 ≤ fields ∧ (∀ n ∈ a.header.drop fields, n = 0) ∧
        zs.length = a.latches.size ∧ tailOk ((byte? bytes j).toList ++ (byte? bytes (j + 1)).toList) then
      return a
    else throw "malformed binary AIGER file"
  | none => throw "not in the standard binary AIGER encoding"

/-- **Soundness of the binary parser**: the file contains the parsed circuit, and no other. -/
theorem parseAig_sound {bytes : ByteArray} {a : Aiger} (h : parseAig bytes = .ok a) :
    IsAig bytes a ∧ ∀ b, IsAig bytes b → b = a := by
  suffices IsAig bytes a from ⟨this, fun b hb => isAig_unique hb this⟩
  unfold parseAig at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i j he
      split at h
      · rename_i hc
        cases h
        refine ⟨hc.1, _, _, rest bytes j, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_, eatAig_spec he⟩
        rw [take_two]; exact hc.2.2.2.2
      · cases h
    · cases h

end VmcCheck
