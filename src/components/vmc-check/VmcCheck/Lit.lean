/-!
# Literals, valuations, clauses and CNF

A single literal encoding is used everywhere (AIGER and CNF): the natural number `2 * x + s`
denotes variable `x` when `s = 0` and its negation when `s = 1`.
-/

namespace VmcCheck

/-- A total Boolean valuation of variables. -/
abbrev Valuation := Nat → Bool

/-- Value of an AIGER-encoded literal. -/
def litVal (v : Valuation) (l : Nat) : Bool := v (l / 2) ^^ (l % 2 == 1)

/-- Complement of a literal. -/
def neg (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

@[simp] theorem litVal_neg (v : Valuation) (l : Nat) : litVal v (neg l) = !litVal v l := by
  unfold litVal neg
  split
  · rename_i h
    have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h0 : l % 2 = 1 := by omega
    have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    simp [h0, h1, h2]

theorem neg_div (l : Nat) : neg l / 2 = l / 2 := by
  unfold neg; split <;> omega

@[simp] theorem litVal_pos (v : Valuation) (x : Nat) : litVal v (2 * x) = v x := by
  have h1 : 2 * x / 2 = x := by omega
  have h2 : 2 * x % 2 = 0 := by omega
  simp [litVal, h1, h2]

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Nat

/-- A CNF formula is a conjunction of clauses. -/
abbrev Cnf := List Clause

/-- `v` satisfies clause `c`. -/
def ClauseSat (v : Valuation) (c : Clause) : Prop := ∃ l ∈ c, litVal v l = true

/-- `v` satisfies every clause of `f`. -/
def CnfSat (v : Valuation) (f : Cnf) : Prop := ∀ c ∈ f, ClauseSat v c

/-- No valuation satisfies `f`. -/
def Unsat (f : Cnf) : Prop := ∀ v, ¬ CnfSat v f

@[simp] theorem cnfSat_nil (v : Valuation) : CnfSat v [] := by simp [CnfSat]

@[simp] theorem cnfSat_cons (v : Valuation) (c : Clause) (f : Cnf) :
    CnfSat v (c :: f) ↔ ClauseSat v c ∧ CnfSat v f := by simp [CnfSat]

@[simp] theorem cnfSat_append (v : Valuation) (f g : Cnf) :
    CnfSat v (f ++ g) ↔ CnfSat v f ∧ CnfSat v g := by
  simp only [CnfSat, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

theorem cnfSat_flatMap {α : Type _} (v : Valuation) (xs : List α) (f : α → Cnf) :
    CnfSat v (xs.flatMap f) ↔ ∀ x ∈ xs, CnfSat v (f x) := by
  simp only [CnfSat, List.mem_flatMap]
  exact ⟨fun h x hx c hc => h c ⟨x, hx, hc⟩, fun h c ⟨x, hx, hc⟩ => h x hx c hc⟩

@[simp] theorem clauseSat_nil (v : Valuation) : ¬ ClauseSat v [] := by simp [ClauseSat]

@[simp] theorem clauseSat_cons (v : Valuation) (l : Nat) (c : Clause) :
    ClauseSat v (l :: c) ↔ litVal v l = true ∨ ClauseSat v c := by simp [ClauseSat]

@[simp] theorem clauseSat_append (v : Valuation) (c d : Clause) :
    ClauseSat v (c ++ d) ↔ ClauseSat v c ∨ ClauseSat v d := by
  simp only [ClauseSat, List.mem_append]
  constructor
  · rintro ⟨l, h | h, hl⟩
    · exact .inl ⟨l, h, hl⟩
    · exact .inr ⟨l, h, hl⟩
  · rintro (⟨l, h, hl⟩ | ⟨l, h, hl⟩)
    · exact ⟨l, .inl h, hl⟩
    · exact ⟨l, .inr h, hl⟩

theorem not_clauseSat (v : Valuation) (c : Clause) :
    ¬ ClauseSat v c ↔ ∀ l ∈ c, litVal v l = false := by
  simp [ClauseSat]

end VmcCheck
