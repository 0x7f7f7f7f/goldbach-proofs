import Conjectures.ArxivProblems.FourHomogeneous.Base
import Conjectures.ArxivProblems.FourHomogeneous.Part01

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- AffineDef -/
section
namespace Chroma.Ten

abbrev Form := List (ℕ × Bool)

def lin : Form → (ℕ → ZMod 3) → ZMod 3
  | [], _ => 0
  | (i, b) :: t, x => (if b then -x i else x i) + lin t x

def Flexible (rows : List Form) : Prop :=
  ∀ es : List (Form × ZMod 3), es.map Prod.fst = rows →
    ∃ x : ℕ → ZMod 3, ∀ q ∈ es, lin q.1 x + q.2 ≠ 0

end Chroma.Ten
end

/- AffineCoeff -/
section
namespace Chroma.Ten

/-- The exponent of variable `i` in the ternary encoding `e`. -/
def adigit (e i : ℕ) : ℕ := e / 3 ^ i % 3

/-- One linear factor. A zero exponent discards the branch at once. -/
def astep (next : ℕ → ℕ) : Form → ℕ → ℕ
  | [], _ => 0
  | (i, b) :: t, e =>
    ((if adigit e i = 0 then 0 else (if b then 2 else 1) * next (e - 3 ^ i))
      + astep next t e) % 3

/-- Coefficient in the product of the given linear forms, modulo three. -/
def acoeff : List Form → ℕ → ℕ
  | [], e => if e = 0 then 1 else 0
  | f :: fs, e => astep (acoeff fs) f e

end Chroma.Ten
end

/- TenForms -/
section
namespace Chroma.Ten

def formF1 : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(2,false),(4,false)],
   [(2,false),(3,true)],
   [(4,false),(5,true)],
   [(0,false),(2,false),(5,false)]]

def formF2 : List Form :=
  [[(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(2,false)],
   [(0,false),(5,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(2,false),(4,false)],
   [(2,false),(3,true)],
   [(4,false),(5,true)]]

def formF3 : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(2,false)],
   [(0,false),(3,false)],
   [(0,false),(5,false)],
   [(0,false),(1,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,true)]]

def formF4 : List Form :=
  [[(1,false)],
   [(3,false)],
   [(3,false)],
   [(5,false)],
   [(6,false)],
   [(0,false),(1,false)],
   [(0,false),(3,false)],
   [(1,false),(2,true)],
   [(2,false),(3,false)],
   [(2,false),(6,false)],
   [(3,false),(4,true)],
   [(4,false),(5,false)],
   [(0,false),(5,false),(6,false)]]

def formF5 : List Form :=
  [[(1,false)],
   [(2,false)],
   [(4,false)],
   [(5,false)],
   [(6,false)],
   [(7,false)],
   [(0,false),(6,false)],
   [(0,false),(7,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(2,false),(3,true)],
   [(3,false),(4,true)],
   [(3,false),(7,true)],
   [(4,false),(5,false)],
   [(5,false),(6,true)],
   [(2,false),(4,false),(7,false)]]

def formF6 : List Form :=
  [[(2,false)],
   [(5,false)],
   [(6,false)],
   [(7,false)],
   [(0,false),(1,false)],
   [(0,false),(6,false)],
   [(0,false),(5,true)],
   [(1,false),(2,false)],
   [(1,false),(6,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(3,false),(7,false)],
   [(4,false),(5,false)],
   [(4,false),(7,true)]]

def formF7 : List Form :=
  [[(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(6,false)],
   [(0,false),(1,false)],
   [(0,false),(6,false)],
   [(0,false),(5,true)],
   [(1,false),(2,false)],
   [(1,false),(6,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,false)]]

def formF7plus : List Form :=
  [[(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(6,false)],
   [(0,false),(1,false)],
   [(0,false),(6,false)],
   [(0,false),(5,true)],
   [(1,false),(2,false)],
   [(1,false),(6,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,false)],
   [(4,false),(7,false)],
   [(4,false),(7,true)]]

def formF8 : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(6,false)],
   [(7,false)],
   [(0,false),(2,false)],
   [(0,false),(7,false)],
   [(0,false),(1,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,true)],
   [(6,false),(7,true)],
   [(0,false),(5,false),(6,false)]]

def formF9 : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(6,false)],
   [(7,false)],
   [(0,false),(4,false)],
   [(0,false),(6,false)],
   [(0,false),(5,true)],
   [(1,false),(2,true)],
   [(2,false),(3,false)],
   [(3,false),(4,true)],
   [(6,false),(7,true)],
   [(0,false),(1,false),(7,false)]]

def formF10 : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(5,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,false)]]

def formF10plus : List Form :=
  [[(0,false)],
   [(1,false)],
   [(2,false)],
   [(3,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(1,false)],
   [(0,false),(5,false)],
   [(0,false),(6,false)],
   [(0,false),(6,true)],
   [(1,false),(2,false)],
   [(1,false),(7,false)],
   [(1,false),(7,true)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(4,false),(5,true)]]

def formE9 : List Form :=
  [[(0,false),(1,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(2,false),(3,true)],
   [(3,false),(4,false)],
   [(3,false),(4,false)],
   [(3,false),(5,false)],
   [(3,false),(6,false)],
   [(3,false),(7,false)],
   [(3,false),(7,false)],
   [(3,false),(6,true)],
   [(3,false),(7,true)],
   [(4,false),(5,true)],
   [(0,false),(3,false),(5,false)],
   [(2,false),(6,false),(7,false)]]

def formT5 : List Form :=
  [[(0,false)],
   [(2,false)],
   [(2,false)],
   [(4,false)],
   [(5,false)],
   [(0,false),(1,false)],
   [(0,false),(2,false)],
   [(0,false),(5,false)],
   [(0,false),(1,true)],
   [(2,false),(3,true)],
   [(4,false),(5,true)],
   [(2,false),(3,false),(4,false)]]

def formA27 : List Form :=
  [[(1,false)],
   [(2,false)],
   [(5,false)],
   [(0,false),(1,false)],
   [(0,false),(2,false)],
   [(0,false),(1,true)],
   [(1,false),(2,false)],
   [(1,false),(4,false)],
   [(1,false),(5,false)],
   [(2,false),(3,true)],
   [(4,false),(5,true)],
   [(2,false),(3,false),(4,false)]]

end Chroma.Ten
end

/- AffineDiff -/
section
namespace Chroma.Ten.AffineCalc

abbrev X := ℕ → ZMod 3

def bump (i : ℕ) (x : X) : X := fun j => x j + if i = j then 1 else 0

theorem bump_comm (i j : ℕ) (x : X) : bump i (bump j x) = bump j (bump i x) := by
  funext k
  exact add_right_comm _ _ _

theorem bump_self (i : ℕ) (x : X) : bump i x i = x i + 1 := by
  simp [bump]

theorem bump_ne {i j : ℕ} (h : j ≠ i) (x : X) : bump j x i = x i := by
  simp [bump, h]

/-- Successive forward differences, one per entry of the list. -/
def diff : List ℕ → (X → ZMod 3) → X → ZMod 3
  | [], g, x => g x
  | i :: s, g, x => diff s g (bump i x) - diff s g x

theorem diff_add (s : List ℕ) (f g : X → ZMod 3) (x : X) :
    diff s (fun y => f y + g y) x = diff s f x + diff s g x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [diff, ih, ih, diff, diff]
    ring

theorem diff_cmul (s : List ℕ) (c : ZMod 3) (g : X → ZMod 3) (x : X) :
    diff s (fun y => c * g y) x = c * diff s g x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [diff, ih, ih, diff, mul_sub]

theorem diff_const (s : List ℕ) (c : ZMod 3) (x : X) :
    diff s (fun _ => c) x = if s = [] then c else 0 := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [diff, ih, ih]
    simp

theorem diff_perm {s t : List ℕ} (h : s.Perm t) (g : X → ZMod 3) (x : X) :
    diff s g x = diff t g x := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => rw [diff, ih, ih, diff]
  | swap i j s =>
    simp only [diff]
    rw [bump_comm i j]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ x).trans (h₂ x)

/-- In the product rule, any one occurrence of direction `i` may
differentiate the coordinate function, and all such terms agree. -/
theorem diff_coord (s : List ℕ) (i : ℕ) (g : X → ZMod 3) (x : X) :
    diff s (fun y => y i * g y) x =
      x i * diff s g x + s.count i * diff (s.erase i) g (bump i x) := by
  induction s generalizing x with
  | nil => simp [diff]
  | cons j s ih =>
    rw [diff, ih, ih, diff]
    by_cases h : j = i
    · subst j
      rw [bump_self, List.count_cons_self, Nat.cast_add, Nat.cast_one, List.erase_cons_head]
      have ha : (s.count i : ZMod 3) *
          (diff (s.erase i) g (bump i (bump i x)) - diff (s.erase i) g (bump i x)) =
          s.count i * diff s g (bump i x) := by
        by_cases hm : i ∈ s
        · rw [diff_perm (List.perm_cons_erase hm) g (bump i x), diff]
        · simp [List.count_eq_zero_of_not_mem hm]
      linear_combination ha
    · rw [bump_ne h, List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h),
        diff, bump_comm i j]
      ring

/-- The product of factorials of all multiplicities. -/
def fac : List ℕ → ZMod 3
  | [] => 1
  | i :: s => (s.count i + 1) * fac s

theorem fac_erase {s : List ℕ} {i : ℕ} (hi : i ∈ s) :
    (s.count i : ZMod 3) * fac (s.erase i) = fac s := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    by_cases h : j = i
    · subst j
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, List.erase_cons_head, fac]
    · have hm := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      rw [List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h),
        fac, List.count_erase_of_ne h, fac, mul_left_comm, ih hm]

theorem fac_ne {s : List ℕ} (h : ∀ i, s.count i < 3) : fac s ≠ 0 := by
  induction s with
  | nil => exact one_ne_zero
  | cons i s ih =>
    rw [fac]
    apply mul_ne_zero
    · have h₀ := h i
      rw [List.count_cons_self] at h₀
      have h₁ : s.count i = 0 ∨ s.count i = 1 := by omega
      rcases h₁ with h₁ | h₁ <;> rw [h₁] <;> decide
    · exact ih fun j => lt_of_le_of_lt List.count_le_count_cons (h j)

end Chroma.Ten.AffineCalc
end

/- AffineSlots -/
section
namespace Chroma.Ten

private theorem adigit_low (e : ℕ) : adigit e 0 = e % 3 := by
  simp [adigit]

private theorem adigit_tail (e j : ℕ) : adigit e (j + 1) = adigit (e / 3) j := by
  simp only [adigit, pow_succ', Nat.div_div_eq_div_mul]

theorem slots_exist (e : ℕ) : ∃ s : List ℕ, ∀ i, s.count i = adigit e i := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases he : e = 0
    · subst e
      exact ⟨[], fun i => by simp [adigit]⟩
    obtain ⟨s, hs⟩ := ih (e / 3) (Nat.div_lt_self (by omega) (by decide))
    refine ⟨List.replicate (e % 3) 0 ++ s.map Nat.succ, ?_⟩
    intro i
    rw [List.count_append]
    cases i with
    | zero =>
      have h : 0 ∉ s.map Nat.succ := by simp
      rw [List.count_replicate_self, List.count_eq_zero_of_not_mem h, Nat.add_zero, adigit_low]
    | succ j =>
      rw [List.count_map_of_injective _ _ Nat.succ_injective, hs, adigit_tail]
      simp [List.count_replicate]

/-- Decrementing a positive trit leaves every other trit unchanged. -/
private theorem adigit_pred {e i : ℕ} (h : 0 < adigit e i) (j : ℕ) :
    adigit (e - 3 ^ i) j = adigit e j - (if i == j then 1 else 0) := by
  induction i generalizing e j with
  | zero =>
    rw [adigit_low] at h
    rw [pow_zero]
    cases j with
    | zero =>
      simp only [adigit_low, beq_self_eq_true, ite_true]
      omega
    | succ j =>
      rw [adigit_tail, adigit_tail, show (e - 1) / 3 = e / 3 by omega]
      simp
  | succ i ih =>
    have hn : 3 ^ (i + 1) ≤ e := by
      by_contra! hlt
      simp [adigit, Nat.div_eq_of_lt hlt] at h
    rw [adigit_tail] at h
    rw [pow_succ'] at hn ⊢
    cases j with
    | zero =>
      simp [adigit_low]
      omega
    | succ j =>
      rw [adigit_tail, adigit_tail, show (e - 3 * 3 ^ i) / 3 = e / 3 - 3 ^ i by omega,
        ih h j]
      simp

theorem slots_erase {s : List ℕ} {e i : ℕ}
    (h : ∀ j, s.count j = adigit e j) (hi : i ∈ s) :
    ∀ j, (s.erase i).count j = adigit (e - 3 ^ i) j := by
  have hp := List.count_pos_iff.mpr hi
  rw [h] at hp
  intro j
  rw [List.count_erase, h, adigit_pred hp]

theorem slots_nil {e : ℕ}
    (h : ∀ j, ([] : List ℕ).count j = adigit e j) : e = 0 := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases he : e = 0
    · exact he
    have hq : e / 3 = 0 := by
      apply ih (e / 3) (Nat.div_lt_self (by omega) (by decide))
      intro j
      rw [← adigit_tail]
      exact h (j+1)
    have hr := h 0
    simp only [List.count_nil, adigit_low] at hr
    omega

end Chroma.Ten
end

/- AffineFlex -/
section
namespace Chroma.Ten

namespace AffineCalc

theorem acoeff_lt (rows : List Form) (e : ℕ) : acoeff rows e < 3 := by
  cases rows with
  | nil => rw [acoeff]; split <;> decide
  | cons f rows =>
    rw [acoeff]
    cases f with
    | nil => rw [astep]; decide
    | cons p t =>
      obtain ⟨i, b⟩ := p
      rw [astep]
      exact Nat.mod_lt _ (by decide)

theorem acoeff_short (rows : List Form) {s : List ℕ} {e : ℕ}
    (hs : ∀ i, s.count i = adigit e i) (hl : s.length < rows.length) :
    acoeff rows e = 0 := by
  induction rows generalizing s e with
  | nil => simp at hl
  | cons f rows ih =>
    rw [List.length_cons] at hl
    rw [acoeff]
    induction f with
    | nil => rfl
    | cons p t iht =>
      obtain ⟨i, b⟩ := p
      rw [astep, iht]
      by_cases hz : adigit e i = 0
      · simp [hz]
      · have hi : i ∈ s := List.count_pos_iff.mp (by rw [hs]; exact Nat.pos_of_ne_zero hz)
        have hl' := List.length_erase_add_one hi
        rw [ite_eq_right hz, ih (slots_erase hs hi) (by omega), mul_zero]
        rfl

/-- Appending an affine factor amounts to the recurrence `astep`.
The constant term drops out because the other factors have smaller degree. -/
theorem diff_form (f : Form) (c : ZMod 3) (g : X → ZMod 3) (s : List ℕ)
    (e : ℕ) (next : ℕ → ℕ) (hs : ∀ i, s.count i = adigit e i)
    (hz : ∀ y, diff s g y = 0)
    (hn : ∀ i ∈ s, ∀ y, diff (s.erase i) g y =
      fac (s.erase i) * (next (e - 3 ^ i) : ZMod 3)) (x : X) :
    diff s (fun y => (lin f y + c) * g y) x = fac s * (astep next f e : ZMod 3) := by
  induction f with
  | nil =>
    simp only [lin, zero_add, diff_cmul, hz, astep, Nat.cast_zero, mul_zero]
  | cons p t ih =>
    obtain ⟨i, b⟩ := p
    have hcoord : diff s (fun y => y i * g y) x =
        if adigit e i = 0 then 0 else fac s * (next (e - 3 ^ i) : ZMod 3) := by
      rw [diff_coord, hz, mul_zero, zero_add]
      by_cases hd : adigit e i = 0
      · rw [ite_eq_left hd, hs, hd, Nat.cast_zero, zero_mul]
      · have hi : i ∈ s := List.count_pos_iff.mp (by rw [hs]; exact Nat.pos_of_ne_zero hd)
        rw [ite_eq_right hd, hn i hi, ← mul_assoc, fac_erase hi]
    let a : ℕ := if b then 2 else 1
    have hsign (y : X) : (if b then -y i else y i) = (a : ZMod 3) * y i := by
      cases b
      · simp [a]
      · change -y i = ((2 : ℕ) : ZMod 3) * y i
        rw [show ((2 : ℕ) : ZMod 3) = -1 by decide, neg_one_mul]
    have heq : (fun y => (lin ((i, b) :: t) y + c) * g y) =
        fun y => (a : ZMod 3) * (y i * g y) + (lin t y + c) * g y := by
      funext y
      rw [lin, hsign, add_assoc, add_mul, mul_assoc]
    rw [heq, diff_add, diff_cmul, hcoord, ih, astep, ZMod.natCast_mod, Nat.cast_add]
    by_cases hd : adigit e i = 0
    · simp [hd]
    · simp only [ite_eq_right hd, Nat.cast_mul, a]
      ring

def value : List (Form × ZMod 3) → X → ZMod 3
  | [], _ => 1
  | q :: es, x => (lin q.1 x + q.2) * value es x

/-- A difference of order at least the number of factors depends only
on the homogeneous coefficient. -/
theorem diff_value (es : List (Form × ZMod 3)) {s : List ℕ} {e : ℕ}
    (hs : ∀ i, s.count i = adigit e i) (hl : es.length ≤ s.length) (x : X) :
    diff s (value es) x = fac s * (acoeff (es.map Prod.fst) e : ZMod 3) := by
  induction es generalizing e s x with
  | nil =>
    change diff s (fun _ => 1) x = fac s * (acoeff [] e : ZMod 3)
    rw [diff_const, acoeff]
    cases s with
    | nil => simp [slots_nil hs, fac]
    | cons i s =>
      have he : e ≠ 0 := by
        intro he
        subst e
        have h := hs i
        simp [adigit] at h
      simp [he]
  | cons q es ih =>
    have hn : ∀ i ∈ s, ∀ y, diff (s.erase i) (value es) y =
        fac (s.erase i) * (acoeff (es.map Prod.fst) (e - 3 ^ i) : ZMod 3) := by
      intro i hi
      exact ih (slots_erase hs hi) (by
        rw [List.length_cons, ← List.length_erase_add_one hi] at hl
        exact Nat.le_of_succ_le_succ hl)
    have hz : ∀ y, diff s (value es) y = 0 := by
      intro y
      cases s with
      | nil => simp at hl
      | cons i s =>
        have h := hn i List.mem_cons_self
        rw [List.erase_cons_head] at h
        rw [diff, h, h, sub_self]
    rw [List.map_cons, acoeff]
    exact diff_form q.1 q.2 (value es) s e (acoeff (es.map Prod.fst)) hs hz hn x

theorem value_spec (es : List (Form × ZMod 3)) (x : X) (h : value es x ≠ 0) :
    ∀ q ∈ es, lin q.1 x + q.2 ≠ 0 := by
  induction es with
  | nil => simp
  | cons q es ih =>
    rw [value, mul_ne_zero_iff] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

end AffineCalc

open AffineCalc

/-- A single nonzero ternary coefficient suffices for all additive constants. -/
theorem flexible_of_acoeff {rows : List Form} {e : ℕ} (h : acoeff rows e ≠ 0) :
    Flexible rows := by
  intro es he
  obtain ⟨s, hs⟩ := slots_exist e
  have hl : es.length ≤ s.length := by
    by_contra! hl
    apply h
    exact acoeff_short rows hs (by rw [← he, List.length_map]; exact hl)
  have hf : fac s ≠ 0 := fac_ne fun i => by
    rw [hs]
    exact Nat.mod_lt _ (by decide)
  have hc : (acoeff rows e : ZMod 3) ≠ 0 := by
    have ht := acoeff_lt rows e
    have hn : acoeff rows e = 1 ∨ acoeff rows e = 2 := by omega
    rcases hn with hn | hn <;> rw [hn] <;> decide
  by_contra hfail
  have hv : value es = fun _ => 0 := by
    funext x
    by_contra hx
    exact hfail ⟨x, value_spec es x hx⟩
  have hd := diff_value es hs hl (fun _ => 0)
  rw [hv, diff_const, he] at hd
  exact mul_ne_zero hf hc (by simpa using hd.symm)

end Chroma.Ten
end

/- TenCoeff -/
section
namespace Chroma.Ten

theorem coeffF1 : acoeff formF1 728 = 2 := by decide +kernel

theorem coeffF2 : acoeff formF2 728 = 2 := by decide +kernel

theorem coeffF3 : acoeff formF3 728 = 2 := by decide +kernel

theorem coeffF4 : acoeff formF4 2185 = 1 := by decide +kernel

theorem coeffF5 : acoeff formF5 6560 = 2 := by decide +kernel

theorem coeffF6 : acoeff formF6 3644 = 1 := by decide +kernel

theorem coeffF7 : acoeff formF7 1457 = 1 := by decide +kernel

theorem coeffF7plus : acoeff formF7plus 5831 = 2 := by decide +kernel

theorem coeffF8 : acoeff formF8 6560 = 2 := by decide +kernel

theorem coeffF9 : acoeff formF9 6560 = 1 := by decide +kernel

theorem coeffF10 : acoeff formF10 728 = 2 := by decide +kernel

theorem coeffF10plus : acoeff formF10plus 6560 = 2 := by decide +kernel

theorem coeffE9 : acoeff formE9 6559 = 1 := by decide +kernel

theorem coeffT5 : acoeff formT5 728 = 1 := by decide +kernel

theorem coeffA27 : acoeff formA27 728 = 2 := by decide +kernel

end Chroma.Ten
end

/- TenFlex -/
section
namespace Chroma.Ten

theorem flexF1 : Flexible formF1 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF1 (by decide))

theorem flexF2 : Flexible formF2 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF2 (by decide))

theorem flexF3 : Flexible formF3 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF3 (by decide))

theorem flexF4 : Flexible formF4 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF4 (by decide))

theorem flexF5 : Flexible formF5 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF5 (by decide))

theorem flexF6 : Flexible formF6 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF6 (by decide))

theorem flexF7 : Flexible formF7 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF7 (by decide))

theorem flexF7plus : Flexible formF7plus :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF7plus (by decide))

theorem flexF8 : Flexible formF8 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF8 (by decide))

theorem flexF9 : Flexible formF9 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF9 (by decide))

theorem flexF10 : Flexible formF10 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF10 (by decide))

theorem flexF10plus : Flexible formF10plus :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffF10plus (by decide))

theorem flexE9 : Flexible formE9 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffE9 (by decide))

theorem flexT5 : Flexible formT5 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffT5 (by decide))

theorem flexA27 : Flexible formA27 :=
  flexible_of_acoeff (ne_of_eq_of_ne coeffA27 (by decide))

end Chroma.Ten
end

/- OSTiles -/
section
/-! Residue graphs with labelled singleton blocks. -/
namespace Chroma.OS
open Finset

structure Tile where
  table : Table
  single : List ℕ

def oneTile : Tile := ⟨[[]],[0]⟩

def cycleTile (n : ℕ) : Tile :=
  ⟨(List.range n).map (fun i => if i = 0 then [1,n-1]
      else [i-1, if i+1 < n then i+1 else 0]),[]⟩

def tiles : ℕ → List Tile
  | 3 => [
    oneTile,
    cycleTile 3]
  | 4 => [
    cycleTile 4,
    ⟨[[1],[0,2,3],[1,3],[1,2]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,5],[3,5],[3,4]],[]⟩]
  | 5 => [
    cycleTile 5,
    ⟨[[1],[0,2,4],[1,3],[2,4],[1,3]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,6],[3,5],[4,6],[3,5]],[]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2]],[0,4]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2,5,6],[4,6],[4,5]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4],[3,5,6],[4,6],[4,5]],[3]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,5],[3,5,6],[3,4],[4,7,8],[6,8],[6,7]],[]⟩]
  | 6 => [
    cycleTile 6,
    ⟨[[1],[0,2,5],[1,3],[2,4],[3,5],[1,4]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,7],[3,5],[4,6],[5,7],[3,6]],[]⟩,
    ⟨[[1,3,4],[0,2],[1,3],[0,2],[0,5,7],[4,6],[5,7],[4,6]],[]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2,5,7],[4,6],[5,7],[4,6]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4],[3,5,7],[4,6],[5,7],[4,6]],[3]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,5],[3,5,6],[3,4],[4,7,9],[6,8],[7,9],[6,8]],[]⟩,
    ⟨[[1],[0,2,4],[1,3,5],[2,4],[1,3],[2]],[0,5]⟩,
    ⟨[[1],[0,2,4],[1,3],[2,4,5],[1,3],[3]],[0,5]⟩,
    ⟨[[1],[0,2,4],[1,3,5],[2,4],[1,3],[2,6,7],[5,7],[5,6]],[0]⟩,
    ⟨[[1],[0,2,4],[1,3],[2,4,5],[1,3],[3,6,7],[5,7],[5,6]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,6],[3,5,7],[4,6],[3,5],[4,8,9],[7,9],[7,8]],[]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,6],[3,5],[4,6,7],[3,5],[5,8,9],[7,9],[7,8]],[]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2,5],[4,6,7],[5,7],[5,6]],[0,4]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2,5,6],[4,6,7],[4,5],[5]],[0,7]⟩,
    ⟨[[1],[0,2,3],[1,3,4],[1,2],[2,5,6],[4,6,7],[4,5],[5,8,9],[7,9],[7,8]],[0]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4],[3,5,6],[4,6,7],[4,5],[5,8,9],[7,9],[7,8]],[3]⟩,
    ⟨[[1,2,3],[0,2],[0,1],[0,4,5],[3,5,6],[3,4],[4,7,8],[6,8,9],[6,7],[7,10,11],[9,11],[9,10]],[]⟩,
    ⟨[[1,4,7],[0,2,3],[1,3],[1,2],[0,5,6],[4,6],[4,5],[0,8,9],[7,9],[7,8]],[0]⟩,
    ⟨[[1,2,3],[0,2,4],[0,1,5],[0],[1],[2]],[3,4,5]⟩,
    ⟨[[1,2,3],[0,2,4],[0,1,5],[0],[1],[2,6,7],[5,7],[5,6]],[3,4]⟩,
    ⟨[[1,2,3],[0,2,4],[0,1,7],[0],[1,5,6],[4,6],[4,5],[2,8,9],[7,9],[7,8]],[3]⟩,
    ⟨[[1,2,3],[0,2,6],[0,1,9],[0,4,5],[3,5],[3,4],[1,7,8],[6,8],[6,7],[2,10,11],[9,11],[9,10]],[]⟩]
  | _ => []

theorem one_mem : oneTile ∈ tiles 3 := .head _

theorem cycle_mem {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 6) : cycleTile n ∈ tiles n := by
  interval_cases n
  · exact .tail _ (.head _)
  all_goals exact .head _

theorem tile_ok {n : ℕ} {t : Tile} (hu : n ≤ 6) (ht : t ∈ tiles n) :
    WellFormed t.table ∧ ∀ i ∈ t.single, i < t.table.length := by
  have h : ∀ b < 7, ∀ s ∈ tiles b, WellFormed s.table ∧ ∀ i ∈ s.single, i < s.table.length := by
    unfold WellFormed
    decide +kernel
  exact h n (Nat.lt_succ_of_le hu) _ ht

end Chroma.OS
end

/- TenDef -/
section
namespace Chroma.Ten
open Finset

structure Core where
  rows : Table
  types : List ℕ
  deriving DecidableEq, Repr

namespace Core

def depth (P : Core) (i : ℕ) : ℕ := P.types[i]?.getD 3

def Port (P : Core) (i : ℕ) : Prop := i < P.rows.length ∧ P.depth i < 3

structure Sound (P : Core) : Prop where
  live : 0 < P.rows.length
  wf : WellFormed P.rows
  sizes : ∀ i < P.rows.length,
    (typed P.rows i).card = if P.depth i < 3 then 2 else 3
  flip : ∀ i < P.rows.length, ∀ j ∈ typed P.rows i, i ∈ typed P.rows j

def Versatile (P : Core) : Prop :=
  ∀ e : ℕ → Hue, (∀ i, P.Port i → e i ≠ topHue) →
    ∃ c : ℕ → Hue, LegalOn P.rows c ∧ ∀ i, P.Port i →
      (c i = topHue ↔ P.depth i = 0) ∧ c i ≠ e i ∧
      (insert (if P.depth i = 1 then topHue else e i) ((typed P.rows i).image c)).card = 2

end Core
end Chroma.Ten
end

/- TenTables -/
section
namespace Chroma.Ten

def F1 : Core :=
  ⟨[[1,4,9],[0,2],[1,3],[2,4],[0,3,5],[4,6],[5,7],[6,8],[7,9],[0,8]],
   [3,1,1,0,3,1,1,0,1,1]⟩

def F2 : Core :=
  ⟨[[1,9,10],[0,2],[1,3],[2,4,10],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],[0,3]],
   [3,1,0,3,1,1,0,1,1,0,0]⟩

def F3 : Core :=
  ⟨[[1,9,10],[0,2],[1,3],[2,4],[3,5],[4,6,10],[5,7],[6,8],[7,9],[0,8],[0,5]],
   [3,1,1,0,1,3,0,1,1,0,0]⟩

def F4 : Core :=
  ⟨[[1,9,10],[0,2,12],[1,3],[2,4],[3,5,11],[4,6],[5,7],[6,8,13],[7,9],[0,8],[0,11],[4,10],[1,13],[7,12]],
   [3,3,0,1,3,0,1,3,0,1,1,0,0,1]⟩

def F5 : Core :=
  ⟨[[1,9,10],[0,2],[1,3],[2,4],[3,5,11],[4,6],[5,7],[6,8],[7,9],[0,8],[0,11],[4,10]],
   [3,1,0,1,3,1,0,1,1,0,0,1]⟩

def F6 : Core :=
  ⟨[[1,9,10],[0,2],[1,3,11],[2,4],[3,5],[4,6,12],[5,7],[6,8,13],[7,9],[0,8],[0,11],[2,10],[5,13],[7,12]],
   [3,0,3,0,1,3,0,3,0,1,0,1,0,1]⟩

def F7 : Core :=
  ⟨[[1,9,10],[0,2],[1,3,11],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],[0,11],[2,10]],
   [3,0,3,0,1,1,0,2,0,1,0,1]⟩

def F7plus : Core :=
  ⟨[[1,9,10],[0,2],[1,3,11],[2,4],[3,5],[4,6],[5,7],[6,8,12],[7,9],[0,8],[0,11],[2,10],[7,13,14],[12,14],[12,13]],
   [3,0,3,0,1,1,0,3,0,1,0,1,3,0,1]⟩

def F8 : Core :=
  ⟨[[1,9,10],[0,2],[1,3],[2,4,12],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],[0,11],[10,12],[3,11]],
   [3,1,1,3,0,1,1,0,1,1,1,1,0]⟩

def F9 : Core :=
  ⟨[[1,9,10],[0,2,12],[1,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],[0,11],[10,12],[1,11]],
   [3,3,1,1,0,1,1,0,1,1,0,1,1]⟩

def F10 : Core :=
  ⟨[[1,9],[0,2],[1,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8]],
   [0,1,1,0,1,1,0,1,2,1]⟩

def F10plus : Core :=
  ⟨[[1,9],[0,2,10],[1,3],[2,4,13],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],[1,11,12],[10,12],[10,11],[3,14,15],[13,15],[13,14]],
   [0,3,0,3,0,1,1,0,1,1,3,0,1,3,0,1]⟩

def E9 : Core :=
  ⟨[[1,8,9],[0,2,9],[1,3],[2,4,18],[3,5,19],[4,6],[5,7,20],[6,8,21],[0,7,17],[0,1],[11,12,18],[10,12,21],[10,11],[14,15,16],[13,15,17],[13,14],[13,18,19],[8,14,20],[3,10,16],[4,16],[6,17],[7,11]],
   [3,3,0,3,3,0,3,3,3,0,3,3,0,3,3,0,3,3,3,0,0,0]⟩

def T5 : Core :=
  ⟨[[1,9,10],[0,2,10],[1,3],[2,4],[3,5],[4,6,11],[5,7,11],[6,8],[7,9],[0,8],[0,1],[5,6]],
   [3,3,1,0,1,3,3,1,1,0,0,1]⟩

def A27 : Core :=
  ⟨[[1,9,10],[0,2,10],[1,3,12],[2,4],[3,5,13],[4,6,11],[5,7,11],[6,8,14],[7,9],[0,8,15],[0,1],[5,6],[2,13],[4,12],[7,15],[9,14]],
   [3,3,3,0,3,3,3,3,0,3,0,1,1,0,1,0]⟩

end Chroma.Ten
end

/- FarRemains -/
section
namespace Chroma.Ten.FarArc

def Remains (P : Core) (i j t : ℕ) : Prop :=
  (P = F2 ∧ i = 5 ∧ j = 7 ∧ t = 3) ∨
  (P = F3 ∧ i = 2 ∧ j = 8 ∧ t = 3) ∨
  (P = F5 ∧ (i = 1 ∨ i = 3) ∧ j = 7 ∧ t = 3) ∨
  (P = F7 ∧ ((i = 4 ∧ j = 7 ∧ t = 4) ∨
    (i = 5 ∧ j = 7 ∧ t = 3) ∨ (i = 7 ∧ j = 9 ∧ t = 3)))

end Chroma.Ten.FarArc
end

/- FoldPalette -/
section
/-! The square with four triangular spokes. The exceptional positions are
those where one incidence of the newly folded edge has to be recoloured. -/
namespace Chroma.Frame.FoldColor
open Finset

abbrev Ring := Fin 4 → Hue

def Spot (x a b c : Hue) : Prop :=
  x ∉ ({a,b,c} : Finset Hue) ∧ ({a,b,c} : Finset Hue).card = 2

structure Tile (x l r y p q u v : Hue) : Prop where
  center : Spot x l r y
  tip : Spot y x p q
  left : Spot p y q u
  right : Spot q y p v

def Fit (a b : Ring) (W : Fin 4 → Prop) (i : Fin 4) (x l r : Hue) : Prop :=
  x ≠ l ∧ x ≠ r ∧ (W i → Spot x l r (b i)) ∧ (¬ W i → x ∈ ({a i,b i} : Finset Hue))

def Cycle (a b : Ring) (W : Fin 4 → Prop) : Prop :=
  ∃ X : Ring, ∀ i, Fit a b W i (X i) (X (i-1)) (X (i+1))

private theorem tip_color : ∀ x w l r : Hue, x ≠ w → x ≠ l → x ≠ r →
    ∃ y : Hue, y ≠ x ∧ y ≠ w ∧ ({l,r,y} : Finset Hue).card = 2 := by decide +kernel

private theorem narrow {u v x l r : Hue} (hne : u ≠ v) (hl : x ≠ l) (hr : x ≠ r)
    (hx : x ∈ ({u,v} : Finset Hue)) : ∃ y, Tile x l r y v u u v := by
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · obtain ⟨y,hy,hy',hc⟩ := tip_color x v l r hne hl hr
    exact ⟨y,⟨⟨by simp [hl,hr,hy.symm],hc⟩,
      by simp [Spot,hy,hy',hne.symm],
      by simp [Spot,hy,hy'.symm,hne.symm],
      by simp [Spot,hy',hy.symm,hne]⟩⟩
  · obtain ⟨y,hy,hy',hc⟩ := tip_color x u l r hne.symm hl hr
    exact ⟨y,⟨⟨by simp [hl,hr,hy.symm],hc⟩,
      by simp [Spot,hy,hy',hne.symm],
      by simp [Spot,hy',hy.symm,hne.symm],
      by simp [Spot,hy,hy'.symm,hne]⟩⟩

private theorem third : ∀ u v : Hue, ∃ p : Hue, p ≠ u ∧ p ≠ v := by decide

private theorem wide {u v x l r : Hue} (hne : u ≠ v) (hx : Spot x l r v) :
    ∃ p, Tile x l r v p u u v ∧ p ≠ v := by
  have hxv : x ≠ v := fun h => hx.1 (by simp [h])
  by_cases he : x = u
  · subst x
    obtain ⟨p,hp,hp'⟩ := third u v
    exact ⟨p,⟨hx,by simp [Spot,hne.symm,hp'.symm,hp],
      by simp [Spot,hp,hp',hne.symm],by simp [Spot,hp.symm,hne,hp']⟩,hp'⟩
  · exact ⟨x,⟨hx,by simp [Spot,hne.symm,hxv.symm,he],
      by simp [Spot,he,hxv,hne.symm],by simp [Spot,Ne.symm he,hne,hxv]⟩,hxv⟩

theorem tiles {a b : Ring} {W : Fin 4 → Prop} (hab : ∀ i, a i ≠ b i)
    (h : Cycle a b W) : ∃ X Y P : Ring, ∀ i,
      Tile (X i) (X (i-1)) (X (i+1)) (Y i) (P i) (a i) (a i) (b i) ∧
      (W i ↔ P i ≠ b i) := by
  obtain ⟨X,hX⟩ := h
  have aux (i : Fin 4) : ∃ y p,
      Tile (X i) (X (i-1)) (X (i+1)) y p (a i) (a i) (b i) ∧
      (W i ↔ p ≠ b i) := by
    obtain ⟨hl,hr,hw,hn⟩ := hX i
    by_cases e : W i
    · obtain ⟨p,hp,hp'⟩ := wide (hab i) (hw e)
      exact ⟨b i,p,hp,iff_of_true e hp'⟩
    · obtain ⟨y,hy⟩ := narrow (hab i) hl hr (hn e)
      exact ⟨y,b i,hy,iff_of_false e (not_not.mpr rfl)⟩
  choose Y P hp using aux
  exact ⟨X,Y,P,hp⟩

theorem place {E : Fin 4 → Hue → Hue → Hue → Prop}
    (k : Fin 4) (a b c d : Hue) (ha : E k a d b) (hb : E (k+1) b a c)
    (hc : E (k+2) c b d) (hd : E (k+3) d c a) :
    ∃ X : Ring, ∀ i, E i (X i) (X (i-1)) (X (i+1)) := by
  let Y : Ring := ![a,b,c,d]
  refine ⟨fun i => Y (i-k), fun i => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j : Fin 4, i = k+j := ⟨i-k,by abel⟩
  change E (k+j) (Y (k+j-k)) (Y (k+j-1-k)) (Y (k+j+1-k))
  rw [show k+j-1-k = j-1 by abel,show k+j+1-k = j+1 by abel,add_sub_cancel_left]
  fin_cases j
  · change E (k+0) a d b
    rw [add_zero]
    exact ha
  · exact hb
  · exact hc
  · exact hd

end Chroma.Frame.FoldColor
end

/- FoldCycle -/
section
namespace Chroma.Frame.FoldColor
open Finset

private theorem skip {s : Finset Hue} (hs : s.card = 2) (d : Hue) :
    ∃ x ∈ s, x ≠ d := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
  by_cases ha : a = d
  · subst d
    exact ⟨b,by simp,hab.symm⟩
  · exact ⟨a,by simp,ha⟩

private theorem ordinary {a b : Ring} {W : Fin 4 → Prop} {i : Fin 4} {x l r : Hue}
    (hw : ¬ W i) (hl : x ≠ l) (hr : x ≠ r) (hx : x ∈ ({a i,b i} : Finset Hue)) :
    Fit a b W i x l r := ⟨hl,hr,fun e => (hw e).elim,fun _ => hx⟩

/-- On the even cycle, every system of two-element lists has a proper choice. -/
theorem plain_cycle {a b : Ring} (hab : ∀ i, a i ≠ b i) :
    Cycle a b (fun _ => False) := by
  let L (i : Fin 4) := ({a i,b i} : Finset Hue)
  have cnt (i : Fin 4) : (L i).card = 2 := by simp [L,hab i]
  by_cases h : ∃ k, ∃ x ∈ L k, x ∉ L (k+1)
  · obtain ⟨k,x,hx,hx'⟩ := h
    obtain ⟨w,hw,hwx⟩ := skip (cnt (k+3)) x
    obtain ⟨z,hz,hzw⟩ := skip (cnt (k+2)) w
    obtain ⟨y,hy,hyz⟩ := skip (cnt (k+1)) z
    have hxy : x ≠ y := fun e => hx' (e ▸ hy)
    exact place (E := Fit a b (fun _ => False)) k x y z w
      (ordinary id hwx.symm hxy hx) (ordinary id hxy.symm hyz hy)
      (ordinary id hyz.symm hzw hz) (ordinary id hzw.symm hwx hw)
  · have inc (i : Fin 4) : L i ⊆ L (i+1) :=
      fun x hx => by_contra fun hn => h ⟨i,x,hx,hn⟩
    have ha : a 0 ∈ L 0 := by simp [L]
    have hb : b 0 ∈ L 0 := by simp [L]
    exact place (E := Fit a b (fun _ => False)) 0 (a 0) (b 0) (a 0) (b 0)
      (ordinary id (hab 0) (hab 0) ha)
      (ordinary id (hab 0).symm (hab 0).symm (inc 0 hb))
      (ordinary id (hab 0) (hab 0) (inc 1 (inc 0 ha)))
      (ordinary id (hab 0).symm (hab 0).symm (inc 2 (inc 1 (inc 0 hb))))

/-- If the two side lists have no common colour other than d, and the
first one contains d, use d on one side and a different colour on the
other, avoiding the already chosen opposite colour z. -/
private theorem flank {S T : Finset Hue} {d z : Hue}
    (hs : S.card = 2) (ht : T.card = 2) (hd : d ∈ S) (hz : z ≠ d)
    (h : ∀ t ∈ S, t ∈ T → t = d) :
    ∃ s ∈ S, ∃ t ∈ T, s ≠ z ∧ t ≠ z ∧ ({s,t,d} : Finset Hue).card = 2 := by
  obtain ⟨t,ht',htd⟩ := skip ht d
  by_cases e : t = z
  · subst z
    by_cases f : d ∈ T
    · obtain ⟨s,hs',hsd⟩ := skip hs d
      have hst : s ≠ t := fun he => hsd (h s hs' (he ▸ ht'))
      exact ⟨s,hs',d,f,hst,htd.symm,by simp [hsd]⟩
    · obtain ⟨b,hb,hbt⟩ := skip ht t
      have hbd : b ≠ d := fun e => f (e ▸ hb)
      exact ⟨d,hd,b,hb,htd.symm,hbt,by simp [hbd]⟩
  · exact ⟨d,hd,t,ht',hz.symm,e,by simp [htd]⟩

private theorem side_choices {S T U : Finset Hue} (d : Hue)
    (hs : S.card = 2) (ht : T.card = 2) (hu : U.card = 2) :
    ∃ s ∈ S, ∃ z ∈ U, ∃ t ∈ T, s ≠ z ∧ t ≠ z ∧ ({t,s,d} : Finset Hue).card = 2 := by
  by_cases hi : ∃ c ∈ S, c ∈ T ∧ c ≠ d
  · obtain ⟨c,hc,hc',hcd⟩ := hi
    obtain ⟨z,hz,hzc⟩ := skip hu c
    exact ⟨c,hc,z,hz,c,hc',hzc.symm,hzc.symm,by simp [hcd]⟩
  · have h (t : Hue) (hs' : t ∈ S) (ht' : t ∈ T) : t = d :=
      by_contra fun hn => hi ⟨t,hs',ht',hn⟩
    have hd : d ∈ S ∨ d ∈ T := by
      by_contra! hn
      have hst : Disjoint S T :=
        disjoint_left.mpr fun t hs' ht' => hn.1 (h t hs' ht' ▸ hs')
      have hall : S ∪ T = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hst,hs,ht]; decide)
      have hm : d ∈ S ∪ T := hall.symm ▸ mem_univ d
      exact hn.2 ((mem_union.mp hm).resolve_left hn.1)
    obtain ⟨z,hz,hzd⟩ := skip hu d
    rcases hd with hd | hd
    · obtain ⟨s,hs',t,ht',hsz,htz,hc⟩ := flank hs ht hd hzd h
      exact ⟨s,hs',z,hz,t,ht',hsz,htz,by rw [insert_comm]; exact hc⟩
    · obtain ⟨t,ht',s,hs',htz,hsz,hc⟩ := flank ht hs hd hzd (fun t ht' hs' => h t hs' ht')
      exact ⟨s,hs',z,hz,t,ht',hsz,htz,hc⟩

private theorem fourth : ∀ s t d : Hue, ∃ x : Hue, x ∉ ({s,t,d} : Finset Hue) := by decide

theorem single_cycle {a b : Ring} (hab : ∀ i, a i ≠ b i) (k : Fin 4) :
    Cycle a b (fun i => i = k) := by
  have cnt (i : Fin 4) : ({a i,b i} : Finset Hue).card = 2 := by simp [hab i]
  obtain ⟨y,hy,z,hz,w,hw,hyz,hwz,h2⟩ :=
    side_choices (b k) (cnt (k+1)) (cnt (k+3)) (cnt (k+2))
  obtain ⟨x,hx⟩ := fourth w y (b k)
  have hxw : x ≠ w := fun e => hx (by simp [e])
  have hxy : x ≠ y := fun e => hx (by simp [e])
  exact place (E := Fit a b (fun i => i = k)) k x y z w
    ⟨hxw,hxy,fun _ => ⟨hx,h2⟩,fun e => (e rfl).elim⟩
    (ordinary (by simp) hxy.symm hyz hy)
    (ordinary (by simp) hyz.symm hwz.symm hz)
    (ordinary (by simp) hwz hxw.symm hw)

end Chroma.Frame.FoldColor
end

/- FoldWide -/
section
namespace Chroma.Frame.FoldColor
open Finset

/-- If a colour is missing we can use it in opposite positions, choosing
the diagonal whose constraints differ first. Otherwise the four prescribed
colours are distinct and exchanging each adjacent pair works. -/
private theorem full_gap : ∀ a b c d : Hue,
    (∃ m : Hue, m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d) ∨
    (Spot b c a a ∧ Spot a b d b ∧ Spot d a c c ∧ Spot c d b d) := by
  unfold Spot
  decide +kernel

private theorem diagonal : ∀ a b c d m : Hue, m ≠ a → m ≠ b → m ≠ c → m ≠ d →
    (a ≠ c ∨ b = d) → ∃ y w : Hue,
    Spot m w y a ∧ Spot y m m b ∧ Spot m y w c ∧ Spot w m m d := by
  unfold Spot
  decide +kernel

private theorem fill (a b c d : Hue) :
    ∃ x y z w : Hue, Spot x w y a ∧ Spot y x z b ∧ Spot z y w c ∧ Spot w z x d := by
  rcases full_gap a b c d with ⟨m,ha,hb,hc,hd⟩ | h
  · by_cases e : a = c
    · obtain ⟨z,x,h₁,h₂,h₃,h₄⟩ := diagonal b c d a m hb hc hd ha (Or.inr e.symm)
      exact ⟨x,m,z,m,h₄,h₁,h₂,h₃⟩
    · obtain ⟨y,w,h⟩ := diagonal a b c d m ha hb hc hd (Or.inl e)
      exact ⟨m,y,m,w,h⟩
  · exact ⟨b,a,d,c,h⟩

private theorem wide_fit {a b : Ring} {i : Fin 4} {x l r : Hue}
    (h : Spot x l r (b i)) : Fit a b (fun _ => True) i x l r :=
  ⟨fun e => h.1 (by simp [e]),fun e => h.1 (by simp [e]),
    fun _ => h,fun e => (e trivial).elim⟩

theorem full_cycle (a b : Ring) : Cycle a b (fun _ => True) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw⟩ := fill (b 0) (b 1) (b 2) (b 3)
  exact place (E := Fit a b (fun _ => True)) 0 x y z w
    (wide_fit hx) (wide_fit hy) (wide_fit hz) (wide_fit hw)

end Chroma.Frame.FoldColor
end

/- FoldWitness -/
section
namespace Chroma.Frame.FoldColor
open Finset

/-- Entry (i,n) encodes a proper colouring missing at most one local condition,
at i. These bit strings were packed from the direct search of the three
adjacency tables tenA, tenB, and petersenSeven. -/
def Witness (s : Table) (e : ℕ × ℕ) : Prop :=
  ∀ j < s.length, PaintTest.unpack e.2 j ∉ (typed s j).image (PaintTest.unpack e.2) ∧
    (j ≠ e.1 → ((typed s j).image (PaintTest.unpack e.2)).card = 2)

/-- The witnesses touch every edge except for a list of at most three pairs. -/
def Covered (s : Table) (cs : List (ℕ × ℕ)) (miss : List (Finset ℕ)) : Prop :=
  miss.length ≤ 3 ∧ (∀ e ∈ cs, Witness s e) ∧
    ∀ i < s.length, ∀ j ∈ typed s i, j < s.length ∧
      (i ∈ cs.map Prod.fst ∨ j ∈ cs.map Prod.fst ∨ ({i,j} : Finset ℕ) ∈ miss)

theorem tenA_cover : Covered tenA
    [(0,210323),(4,227105),(5,647041),(7,450115)] [{2,6},{3,8},{8,9}] := by
  unfold Covered Witness
  decide +kernel

theorem tenB_cover : Covered tenB
    [(0,226563),(1,471132),(3,277716),(7,776073),(9,897750)] [{2,6},{4,6},{5,8}] := by
  unfold Covered Witness
  decide +kernel

theorem gp_cover : Covered petersenSeven
    [(0,213752083),(1,71071564),(3,149412292),(4,60794641),(9,59729732),
     (12,64196903),(13,212977505)] [{5,6},{8,10}] := by
  unfold Covered Witness
  decide +kernel

end Chroma.Frame.FoldColor
end

/- QuadRead -/
section
/-! Four ports in order, two base-four digits per port, low digit first.
A size outside the four small cases calls for every good border. -/
namespace Chroma.Border.Quad

def read (w : ℕ) : Border 4 :=
  fun i => (pickHue w (2 * i.val), pickHue w (2 * i.val + 1))

def goal (n : ℕ) : Border 4 → Prop :=
  if n = 6 ∨ n = 8 then end68
  else if n = 10 then end10
  else if n = 12 then end12
  else fun _ => True

end Chroma.Border.Quad
end

/- HouseTables -/
section
/-! Four holes after removing one port of a three-edge cut. -/
namespace Chroma.House

def a : Table := [[1,2,4],[0,3,5],[0,3],[1,2],[0,5],[1,4]]
def q : Table := [[1,4,5],[0,6,7],[3,4,6],[2,5,7],[0,2],[0,3],[1,2],[1,3]]
def d : Table := [[2,5,6],[4,5,9],[0,5,7],[6,7,8],[1,8,9],[0,1,2],[0,3],[2,3],[3,4],[1,4]]
def pp : Table := [[1],[0]]
def pt : Table := [[1],[0,2,3],[1,3],[1,2]]
def tt : Table := [[1,2,3],[0,2],[0,1],[0,4,5],[3,5],[3,4]]
def home : Table := [[1,2,4],[0,2,3],[0,1],[1,4],[0,3]]

/-- The two remaining ports c, e are ordered. A new vertex joins p and q. -/
structure Row where
  s : Table
  c : ℕ
  e : ℕ
  p : ℕ
  q : ℕ
deriving DecidableEq

def a23 : Row := ⟨a,2,3,4,5⟩
def a24 : Row := ⟨a,2,4,3,5⟩
def a25 : Row := ⟨a,2,5,3,4⟩
def q45 : Row := ⟨q,4,5,6,7⟩
def q47 : Row := ⟨q,4,7,5,6⟩
def d67 : Row := ⟨d,6,7,8,9⟩
def d68 : Row := ⟨d,6,8,7,9⟩
def d69 : Row := ⟨d,6,9,7,8⟩
def d86 : Row := ⟨d,8,6,7,9⟩
def d89 : Row := ⟨d,8,9,6,7⟩
def d96 : Row := ⟨d,9,6,7,8⟩
def d98 : Row := ⟨d,9,8,6,7⟩
def pt02 : Row := ⟨pt,0,2,0,3⟩
def pt20 : Row := ⟨pt,2,0,0,3⟩
def tt12 : Row := ⟨tt,1,2,4,5⟩
def tt14 : Row := ⟨tt,1,4,2,5⟩

def rows : List Row :=
  [a23,a24,a25,q45,q47,d67,d68,d69,d86,d89,d96,d98,pt02,pt20,tt12,tt14]

def pin (i j x : ℕ) : List ℕ := if i = j then [x] else []

def patch (s : Table) (extra : ℕ → List ℕ) (more : Table) : Table :=
  (List.range s.length).map (fun i => s[i]?.getD [] ++ extra i) ++ more

def Row.toTip (r : Row) (x i : ℕ) : List ℕ := pin i r.p x ++ pin i r.q x

def Row.shore (r : Row) : Table :=
  patch r.s (r.toTip r.s.length) [[r.p,r.q]]

def Row.ports (r : Row) : Fin 3 → ℕ := ![r.c,r.s.length,r.e]

def Row.out (r : Row) (i : ℕ) : List ℕ :=
  let n := r.s.length
  pin i r.c (n+2) ++ pin i r.e (n+4) ++ r.toTip (n+5) i

def Row.rest (r : Row) : Table :=
  let n := r.s.length
  [[n+1,n+2,n+4],[n,n+2,n+3],[n,n+1,r.c],[n+1,n+4,n+5],
   [n,n+3,r.e],[r.p,r.q,n+3]]

def Row.whole (r : Row) : Table := patch r.s r.out r.rest

end Chroma.House
end

/- HousePatch -/
section
/-! Adding vertices at the end of a numbered table. -/
namespace Chroma.House
open Finset
variable {V : Type} {s t : Table} {extra : ℕ → List ℕ}
  {f g : ℕ → V} {i n : ℕ}

def joined (n : ℕ) (f g : ℕ → V) (i : ℕ) := if i < n then f i else g (i-n)

theorem joined_old (hi : i < n) : joined n f g i = f i := ite_eq_left hi

theorem joined_new (n : ℕ) (f g : ℕ → V) (i : ℕ) :
    joined n f g (n+i) = g i := by simp [joined]

theorem joined_at (n : ℕ) (f g : ℕ → V) :
    joined n f g n = g 0 := joined_new n f g 0

theorem patch_length (s : Table) (extra : ℕ → List ℕ) (t : Table) :
    (patch s extra t).length = s.length + t.length := by simp [patch]

theorem patch_old (hi : i < s.length) :
    typed (patch s extra t) i = typed s i ∪ (extra i).toFinset := by
  rw [typed,patch,List.getElem?_append_left (by simpa using hi)]
  simp [typed,hi]

theorem patch_new (s : Table) (extra : ℕ → List ℕ) (t : Table) (j : ℕ) :
    typed (patch s extra t) (s.length + j) = typed t j := by
  rw [typed,patch,List.getElem?_append_right (by simp)]
  simp [typed]

variable [DecidableEq V] {G H : Frame V}

private theorem joined_image (n m : ℕ) (f g : ℕ → V) :
    (range (n+m)).image (joined n f g) = (range n).image f ∪ (range m).image g := by
  ext x
  simp only [mem_image,mem_range,mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hm : i < n
    · exact .inl ⟨i,hm,(joined_old hm).symm⟩
    · exact .inr ⟨i-n,by omega,(ite_eq_right hm).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,joined_old hi⟩
    · exact ⟨n+j,by omega,joined_new n f g j⟩

theorem patch_model (h : H.Models s f) (hw : WellFormed s)
    (hv : G.verts = H.verts ∪ (range t.length).image g)
    (hc : G.verts.card = s.length + t.length)
    (he : ∀ i < s.length, G.nb (f i) = H.nb (f i) ∪
      (extra i).toFinset.image (joined s.length f g))
    (hm : ∀ j < t.length, G.nb (g j) = (typed t j).image (joined s.length f g)) :
    G.Models (patch s extra t) (joined s.length f g) := by
  have eq : G.verts = (range (patch s extra t).length).image (joined s.length f g) := by
    rw [patch_length,joined_image,← h.verts,hv]
  refine ⟨eq,card_image_iff.mp (by rw [← eq,hc,card_range,patch_length]),?_⟩
  intro i hi
  rw [patch_length] at hi
  by_cases h₀ : i < s.length
  · rw [joined_old h₀,he i h₀,patch_old h₀,image_union,h.nb i h₀]
    have hi' : (typed s i).image (joined s.length f g) = (typed s i).image f :=
      image_congr fun _ hj => joined_old (mem_range.mp (hw i h₀ hj))
    rw [hi']
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₀)
  rw [joined_new,patch_new,hm j (by omega)]

theorem mem_pin (f : ℕ → V) (x : V) (i j k : ℕ) :
    x ∈ (pin i j k).toFinset.image f ↔ i = j ∧ x = f k := by
  by_cases he : i = j <;> simp [pin,he]

end Chroma.House
end

/- QuadFourTab -/
section
namespace Chroma

def House.square : Table := [[1,3],[0,2],[1,3],[0,2]]

def QuadSheet.squareTips : Fin 4 → ℕ := ![0,1,2,3]

def QuadSheet.ptTips : Fin 4 → ℕ := ![0,0,2,3]

end Chroma
end

/- QuadFourShape -/
section
/-! A simple four-vertex frame of mass eight is a square or a triangle
with a pendant edge. Neither connectivity nor a degree lower bound is
needed as a separate hypothesis. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {H : Frame V} {x y z : V}

theorem models_of_mass {s : Table} {f : ℕ → V} (hw : WellFormed s)
    (hn : H.verts.card = s.length) (hm : H.mass = ∑ i ∈ range s.length, (typed s i).card)
    (hv : H.verts = (range s.length).image f)
    (he : ∀ i < s.length, (typed s i).image f ⊆ H.nb (f i)) : H.Models s f := by
  have hi := card_image_iff.mp (show ((range s.length).image f).card = (range s.length).card by
    rw [← hv, hn, card_range])
  have cp : H.Copy s f := ⟨hv.ge, hi, he⟩
  refine ⟨hv, hi, ?_⟩
  intro i h
  symm
  refine eq_of_subset_of_card_le (he i h) ?_
  rw [cp.card h hw]
  by_contra! hn'
  have ht : (∑ j ∈ range s.length, (typed s j).card) <
      ∑ j ∈ range s.length, (H.nb (f j)).card := by
    refine sum_lt_sum (fun j hj => ?_) ⟨i, mem_range.mpr h, hn'⟩
    rw [← cp.card (mem_range.mp hj) hw]
    exact card_le_card (he j (mem_range.mp hj))
  unfold mass at hm
  rw [hv, sum_image hi] at hm
  exact (ne_of_lt ht) hm.symm

private theorem fourth_point (hc : H.verts.card = 4) (hx : x ∈ H.verts)
    (hy : y ∈ H.verts) (hz : z ∈ H.verts) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ w ∈ H.verts, w ∉ ({x,y,z} : Finset V) ∧ H.verts = {w,x,y,z} := by
  have hs := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have ht := card_sdiff_add_card_eq_card hs
  rw [hc, card_insert_of_notMem (by simp [hxy,hxz]), card_pair hyz] at ht
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (H.verts \ {x,y,z}).card = 1 by omega)
  have hp := mem_sdiff.mp (show w ∈ H.verts \ {x,y,z} by rw [hw]; simp)
  refine ⟨w, hp.1, hp.2, ?_⟩
  have he := (union_sdiff_of_subset hs).symm
  rwa [hw, union_singleton] at he

private theorem four_pendant (hc : H.verts.card = 4) (hm : H.mass = 8)
    (hx : x ∈ H.verts) (hd : (H.nb x).card = 3) : H.Has House.pt := by
  have hx' : H.nb x = H.verts.erase x := by
    refine eq_of_subset_of_card_le (fun _ he => mem_erase.mpr ⟨(H.ne he).symm, H.sub he⟩) ?_
    rw [card_erase_of_mem hx, hc, hd]
  have hu : ∃ u ∈ H.verts.erase x, 2 ≤ (H.nb u).card := by
    by_contra! ht
    have hl : (∑ u ∈ H.verts.erase x, (H.nb u).card) ≤ ∑ _ ∈ H.verts.erase x, 1 :=
      sum_le_sum fun u he => Nat.le_of_lt_succ (ht u he)
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx] at hl
    have hp := add_sum_erase H.verts (fun u => (H.nb u).card) hx
    unfold mass at hm
    omega
  obtain ⟨u, hu, hu'⟩ := hu
  have hxu : u ∈ H.nb x := hx'.symm ▸ hu
  obtain ⟨v, hv, hnv⟩ := not_subset.mp (show ¬ H.nb u ⊆ {x} by
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    omega)
  have hxv : v ∈ H.nb x := by rw [hx']; exact mem_erase.mpr ⟨fun e =>
    hnv (mem_singleton.mpr e), H.sub hv⟩
  obtain ⟨w, hw, hnw, hv'⟩ := fourth_point hc hx (H.sub hxu) (H.sub hxv)
    (H.ne hxu) (H.ne hxv) (H.ne hv)
  have hxw : w ∈ H.nb x := by
    rw [hx']
    exact mem_erase.mpr ⟨fun e => hnw (mem_insert.mpr (.inl e)), hw⟩
  let f := fun i : ℕ => ([w,x,u,v][i]?).getD x
  refine ⟨f, models_of_mass (by unfold WellFormed; decide) hc (by rw [hm]; decide) ?_ ?_⟩
  · rw [show range House.pt.length = {0,1,2,3} by decide]
    simp only [image_insert, image_singleton]
    exact hv'
  intro i hi
  change i < 4 at hi
  interval_cases i
  · rw [show typed House.pt 0 = {1} by decide, image_singleton]
    exact singleton_subset_iff.mpr (H.symm hxw)
  · rw [show typed House.pt 1 = {0,2,3} by decide, image_insert, image_insert, image_singleton]
    exact insert_subset hxw (insert_subset hxu (singleton_subset_iff.mpr hxv))
  · rw [show typed House.pt 2 = {1,3} by decide, image_insert, image_singleton]
    exact insert_subset (H.symm hxu) (singleton_subset_iff.mpr hv)
  · rw [show typed House.pt 3 = {1,2} by decide, image_insert, image_singleton]
    exact insert_subset (H.symm hxv) (singleton_subset_iff.mpr (H.symm hv))

private theorem four_square (hc : H.verts.card = 4) (hm : H.mass = 8)
    (hd : ∀ x ∈ H.verts, (H.nb x).card ≤ 2) : H.Has House.square := by
  have degree (x) (hx : x ∈ H.verts) : (H.nb x).card = 2 := by
    refine le_antisymm (hd x hx) ?_
    by_contra! he
    have ht : H.mass < ∑ _ ∈ H.verts, 2 := sum_lt_sum hd ⟨x, hx, he⟩
    rw [hm, sum_const, smul_eq_mul, hc] at ht
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.verts.card by omega)
  obtain ⟨u, v, huv, hp⟩ := card_eq_two.mp (degree _ hx)
  have hxu : u ∈ H.nb x := by rw [hp]; simp
  have hxv : v ∈ H.nb x := by rw [hp]; simp
  obtain ⟨w, hw, hnw, hv⟩ := fourth_point hc hx (H.sub hxu) (H.sub hxv)
    (H.ne hxu) (H.ne hxv) huv
  have hw' : H.nb w = {u,v} := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) (by rw [degree _ hw, card_pair huv])
    have h := H.sub ht
    rw [hv, mem_insert, mem_insert] at h
    rcases h with rfl | rfl | h
    · exact (H.loop _ ht).elim
    · have hu := H.symm ht
      rw [hp] at hu
      exact (hnw (mem_insert_of_mem hu)).elim
    · exact h
  have hwu : u ∈ H.nb w := by rw [hw']; simp
  have hwv : v ∈ H.nb w := by rw [hw']; simp
  let f := fun i : ℕ => ([w,u,x,v][i]?).getD x
  refine ⟨f, models_of_mass (by unfold WellFormed; decide) hc (by rw [hm]; decide) ?_ ?_⟩
  · rw [show range House.square.length = {0,1,2,3} by decide]
    simp only [image_insert, image_singleton]
    exact hv.trans (congrArg (insert w) (insert_comm x u _))
  intro i hi
  change i < 4 at hi
  interval_cases i
  · rw [show typed House.square 0 = {1,3} by decide, image_insert, image_singleton]
    exact hw'.ge
  · rw [show typed House.square 1 = {0,2} by decide, image_insert, image_singleton]
    exact insert_subset (H.symm hwu) (singleton_subset_iff.mpr (H.symm hxu))
  · rw [show typed House.square 2 = {1,3} by decide, image_insert, image_singleton]
    exact hp.ge
  · rw [show typed House.square 3 = {0,2} by decide, image_insert, image_singleton]
    exact insert_subset (H.symm hwv) (singleton_subset_iff.mpr (H.symm hxv))

theorem four_point_shape (hc : H.verts.card = 4) (hh : H.holes = 4) :
    H.Has House.square ∨ H.Has House.pt := by
  have hm : H.mass = 8 := by have := H.mass_holes; omega
  by_cases h : ∃ x ∈ H.verts, (H.nb x).card = 3
  · obtain ⟨x, hx, hd⟩ := h
    exact .inr (four_pendant hc hm hx hd)
  refine .inl (four_square hc hm fun x hx => ?_)
  have he : (H.nb x).card ≠ 3 := fun e => h ⟨x, hx, e⟩
  have := H.bound x
  omega

end Chroma.Frame
end

/- QuadCores -/
section
namespace Chroma.Board

def quadCores : List Board := [
  packed 2 2203318551555 0,
  packed 4 2484366374775810903285040131 0,
  packed 4 2481934355604507122077337091 0,
  packed 6 1224010383916772911964432903282533377377283 0,
  packed 6 1224010383916535228695223697307678288512003 0,
  packed 6 1223321843693262184654200504496002928412163 0,
  packed 6 959939267625509028292897740567541716026883 0,
  packed 6 960960114705751749582704297286669706398723 0,
  packed 8 492224805727437841581533256552590755646955746332328199171 0,
  packed 8 492224805727370939688868082720476225423856573066403775491 0,
  packed 8 492030998884060809735063808122349152809188786755451880451 0,
  packed 8 492224805727370939688868082482792956214650598211314910211 0,
  packed 8 492030998884060809735063807963892837225176907824075506691 0,
  packed 8 492224805727437840896980716791533719713419730332500231171 0,
  packed 8 492032121317251377630266557987313863371927107441575461891 0,
  packed 8 491455190628687357647175325649172556462493948794779337731 0,
  packed 8 492032121317251377626278874237643603240668470118772507651 0,
  packed 8 270488106910949126594057611971405014120341594708871021571 0,
  packed 8 492032121317251377630266557987313839759734123673953043971 0,
  packed 8 418182729974242249917812821314128443830671123050119955971 0,
  packed 8 491740288624502625563621531730936647373846766724492625411 0,
  packed 8 344046022133222129601447540160554847369932659053485689091 0,
  packed 8 344046016275573895409421006051043230205730034313839579651 0,
  packed 8 196351390255046812805419461948813523728296241626141299971 0]

end Chroma.Board
end

/- QuadMarkData -/
section
namespace Chroma.Board

def quadBoard (z : ℕ × ℕ) : Board :=
  { (quadCores[z.1]?.getD (packed 0 0 0)) with span := bitPair z.2 }

def qm0 : List (ℕ × ℕ) := [(0,650),(0,455),(0,1430)]
def qm1 : List (ℕ × ℕ) := [(2,266390),(1,2130050),(2,8330),(1,1069202),(2,295505),(1,1332305),(2,1332500),(1,5325125),(2,557600),(1,1069397),(2,282965),(1,1065350),(2,20870),(1,1073249),(2,278930),(1,2130245)]
def qm2 : List (ℕ × ℕ) := [(6,33563144),(6,557186),(3,8724152450),(7,33563144),(5,1074013448),(7,33821960),(5,533000),(6,270041153),(5,8598589700),(6,17056130),(6,151404800),(6,17338628),(6,134627393),(5,1074271748),(6,67731521),(6,17064200)]
def qm3 : List (ℕ × ℕ) := [(5,4299690500),(6,33833537),(7,17049092),(5,68686340),(5,1210061828),(6,101007872),(6,84508928),(5,528965),(6,16785737),(6,67178630),(7,16785989),(6,282758),(5,545300),(6,33837572),(6,67453058),(3,4378919042)]
def qm4 : List (ℕ × ℕ) := [(5,17371652),(5,4299432200),(6,17334593),(5,68440340),(4,4362355013),(5,1141920788),(3,21810381125),(6,34112000),(7,1090786580),(5,1074025748),(6,17200849160),(3,4364206145),(7,1141393424),(5,8598331400),(6,83956037),(6,336937025)]
def qm5 : List (ℕ × ℕ) := [(4,4362358865),(5,5441065988),(5,4367585540),(5,1074009413),(6,336941060),(7,17044805),(6,17200845125),(6,1343230037),(6,1090801940),(7,1141130321),(5,5373170948),(7,83906885),(5,4299444500),(6,1141194833),(6,286544132),(5,1090852100)]
def qm6 : List (ℕ × ℕ) := [(3,4378923089),(7,84165701),(6,1343504465),(3,4379182145),(6,1360007444),(3,4378919237),(5,8598343700),(6,1107575312),(6,134348930),(6,337215488),(6,16781702),(6,67182665),(7,16781702),(6,286793),(3,4363141445),(3,4363141250)]
def qm7 : List (ℕ × ℕ) := [(4,4362354818),(5,1141908488),(6,1091076368),(6,84234500),(6,67457093),(6,84230465),(6,269766725),(5,4299428165),(3,4363145297),(5,1141904453),(5,1142166788),(6,1090797905),(5,68424005),(6,17060165),(5,4316270852),(3,8724152645)]
def qm8 : List (ℕ × ℕ) := [(5,8598327365),(5,68428040),(6,269762690)]
def qm9 : List (ℕ × ℕ) := [(13,17867200266305),(20,4468913505296),(20,8797167042848),(18,279309193220),(21,4328800772),(22,34393292930),(8,35734127902850),(16,136315010),(22,2148042752),(21,2233385099264),(21,146037309440),(19,34112000),(18,142936511611010),(18,558345756680),(19,33587330),(18,558345781760)]
def qm10 : List (ℕ × ℕ) := [(21,8590491656),(22,2147516546),(18,137480898560),(21,2148009992),(13,35734127902850),(20,137438963720),(20,4535485470740),(19,68753064017),(20,4398047040020),(20,68755129409),(20,4316987522),(12,2149580930),(14,558345748610),(15,296353792130),(12,4399125495938),(20,70866994241)]
def qm11 : List (ℕ × ℕ) := [(22,5369774210),(19,77443629137),(14,137447342405),(18,68681825),(18,68724195425),(18,68685860),(18,68724199460),(20,18350657),(18,68182280),(18,68723687810),(18,68723695880),(20,8616153092),(18,279172907585),(18,279172882505),(16,136593473),(18,68723704385)]
def qm12 : List (ℕ × ℕ) := [(18,68723708420),(20,4334817284),(18,279172891010),(14,35497904701505),(14,72026601553985),(18,18167711662145),(18,71468255813705),(18,279172878470),(14,18167711662145),(18,71468255809670),(20,8598589700),(18,69797486600),(18,279173144600),(18,136593680),(18,70871289860),(20,4299690500)]
def qm13 : List (ℕ × ℕ) := [(21,1076110340),(21,1075319816),(20,4299165830),(21,4295508041),(20,1074283073),(18,69798002720),(21,1074795650),(18,279173402660),(20,1074020738),(21,4295245958),(18,559419555905),(18,279173136530),(18,71468256067730),(18,68740482560),(20,35918084),(18,627069419585)]
def qm14 : List (ℕ × ℕ) := [(18,69797511680),(18,279189652610),(18,137447620880),(18,2215776260),(18,279206447360),(18,137515516160),(22,17196650882),(18,1210384400),(21,19144964),(20,17834057),(18,279206430785),(20,1091592200),(20,85966455938),(20,68719481990),(20,266630),(21,1577033)]
def qm15 : List (ℕ × ℕ) := [(18,68161670),(18,68723675270),(18,68165705),(18,68723679305),(18,279172899080),(20,4334813249),(18,279172911620),(22,1074021506),(21,73019179016),(20,4398046781720),(18,68859990020),(21,1107559940),(21,1116693073928),(20,68737303682),(21,2164525316),(18,137464382480)]
def qm16 : List (ℕ × ℕ) := [(18,137515499585),(20,68720006660),(18,137515503620),(16,68714561),(18,68698400),(18,68740449410),(18,1141973000),(18,279189685760),(18,68757227585),(20,69793236098),(21,70887934208),(22,6443532353),(18,68757244160),(18,68860002560),(22,17196655169),(18,70871302400)]
def qm17 : List (ℕ × ℕ) := [(18,1142489120),(18,279173398625),(18,71468256329825),(20,18354692),(21,17830274),(21,69799519232),(18,416620216385),(20,17830022),(14,559419555905),(14,35219805634625),(16,137447620673),(14,137447620673),(15,8659402817),(20,2165346308),(20,69793244168),(20,4466765997080)]
def qm18 : List (ℕ × ℕ) := [(18,68740973600),(18,68859985985),(22,1074284609),(21,1116693864452),(21,78387381248),(18,68724212000),(18,281320489025),(16,68724228161),(14,68714561),(14,68724228161),(14,281320489025),(15,4430757953),(14,17611513528385),(16,68859985985),(14,627069419585),(16,137515499585)]
def qm19 : List (ℕ × ℕ) := [(15,300649807937),(14,416620216385),(14,279241031810),(16,279241031810),(14,4677487820930),(13,17871363113090),(18,279173415200),(18,70871285825),(20,2165342273),(18,9075802767425),(18,279206434820),(14,2215772225),(18,4956660695105),(18,279241031810),(20,68737311752),(18,279206692880)]
def qm20 : List (ℕ × ℕ) := [(16,279173431361),(15,1208500289),(14,4400462561345),(10,2166374465),(16,279206559809),(13,17867064508481),(20,73018647560),(21,1116693602369),(21,77313638465),(18,4677487820930),(16,68740513922),(14,69797478530),(14,279173152898),(15,73283928194),(14,17609366192258),(13,17868137758850)]
def qm21 : List (ℕ × ℕ) := [(23,4956392521988),(18,68740457480),(18,69797478530),(18,279173169680),(20,1109409857),(18,279189660680),(22,73015501316),(18,4535762288705),(21,77330415872),(20,85966464008),(18,279309189185),(18,279190176800),(14,17609366470721),(18,68757231620),(16,137464184897),(14,4956660695105)]
def qm22 : List (ℕ × ℕ) := [(16,558413905985),(18,279241064960),(14,1210122305),(14,279309189185),(18,69831034880),(14,558346027073),(15,77579944001),(14,138521149505),(19,68753326352),(18,558362530820),(18,558362788880),(18,558413905985),(20,68755133444),(16,279309189185),(14,558413905985),(14,1141964930)]
def qm23 : List (ℕ × ℕ) := [(15,142271840321),(14,70871285825),(14,279173431361),(21,279239999618),(18,137464124420),(18,279241039880),(21,4312285448),(20,4399120794128),(18,558346027280),(20,1091584130),(18,138521149505),(14,9075802767425),(18,2215772225),(14,17746813255745),(13,17867132108930),(13,17867064230018)]
def qm24 : List (ℕ × ℕ) := [(16,68757356609),(20,4536559224848),(12,2216755265),(14,35218732105793),(18,137447375360),(18,68419730),(20,68719486025),(18,85460000),(22,1074288896),(21,77314691072),(21,1117798794752),(18,68723933330),(18,68427800),(18,280246689800),(18,280246714880),(18,68723941400)]
def qm25 : List (ℕ × ℕ) := [(20,35914049),(21,4296560648),(22,1073762690),(18,68825384960),(18,137447604305),(20,528965),(21,1314950),(21,1074267209),(20,137438959685),(18,136577105),(18,136581140),(20,270665),(21,2367557),(18,137447608340),(20,18088322),(13,35734127903045)]
def qm26 : List (ℕ × ℕ) := [(12,2149581125),(14,558345748805),(18,68791828610),(18,136319045),(20,68719748360),(18,68757489680),(21,77313900548),(22,2147779649),(18,558345769220),(18,68791836680),(18,137447346245),(21,1091044616),(21,1117767345152),(13,17936051863682),(13,22282290331778),(8,17936051863682)]
def qm27 : List (ℕ × ℕ) := [(14,35218731831377),(14,558345752657),(12,2149584977),(14,137447346257),(16,137447346257),(15,8592035921),(14,558362526785),(12,2166359105),(14,68723949698),(16,68436098),(16,68723949698),(14,17610439721090),(15,4363387010),(14,280246681730),(14,17888538787970),(16,68791828610)]
def qm28 : List (ℕ × ℕ) := [(12,17610440704130),(14,347896545410),(18,68452880),(21,70872209408),(18,137464120385),(18,68723966480),(21,5369250824),(21,2148800516),(18,68791861760),(18,137447358785),(18,137464136960),(22,18270404738),(18,280246681730),(18,347896553480),(20,4299432200),(18,558345752645)]
def qm29 : List (ℕ × ℕ) := [(18,558346010705),(20,35655749),(18,137447362820),(18,1210126340),(18,138521166080),(18,2216034320),(20,18096392),(19,274911495233),(18,558345765185),(19,33849665),(18,347896578560),(18,347896545410),(20,4316995592),(21,18882881),(18,71536979476610),(20,1074287108)]
def qm30 : List (ℕ × ℕ) := [(18,138521153540),(19,274911757568),(18,71747428679810),(18,558362526785),(22,5370041600),(21,1189711204352),(14,68436293),(12,4399125496133),(15,296353792325),(14,71747428680005),(12,280247664965),(11,17868205080641),(23,4677237216260),(14,4468112425025),(16,4677488099393),(15,4471330504769)]
def qm31 : List (ℕ × ℕ) := [(14,4399388754245),(16,279173153093),(15,1141129541),(16,279189717317),(9,17868204802373),(12,4677223579973),(13,89335319757125),(18,71469397770305),(16,71468323963205),(20,17662247715905),(19,5497579454720),(19,4466782847057),(18,137447342210),(18,136323080),(18,137447350280),(20,35651714)]
def qm32 : List (ℕ × ℕ) := [(18,558345748610),(20,73036465217),(9,17868205867073),(12,4677290754113),(13,17868205916225),(20,4467857572880),(21,4471081943312),(21,17868205130756),(18,4468112425025),(22,4690125263120),(23,23386096926740),(16,4467038617730),(17,4677219401858),(15,17884248014978),(22,69793761284),(18,71468392120385)]
def qm33 : List (ℕ × ℕ) := [(21,2233400824064),(10,35218748620865),(19,4952164468736),(19,35734664775680),(12,35218731827330),(22,5501921267984),(21,5514755838224),(8,89335319757125),(17,4677219402053),(16,4467038617925),(15,17884248015173),(23,9354438770696),(18,2283929600),(21,35660288),(20,533000),(21,2105474)]
def qm34 : List (ℕ × ℕ) := [(20,4317249857),(20,4398046777685),(20,68737566017),(18,85197905),(18,68178245),(14,89356794593345),(16,4467038621777),(17,4677219663953),(15,17884248019025),(20,17593528500545),(18,71468272845905),(16,4467106775105),(18,1159005200),(22,74089255172),(21,73036484864),(16,71537047633985)]
def qm35 : List (ℕ × ℕ) := [(15,17888544030785),(18,280314855680),(22,85916127557),(18,69882414080),(18,17889612595265),(20,4466765993045),(20,4403419693328),(18,280314843140),(21,4313075972),(20,85966718273),(18,4467106775105),(22,73015760132),(21,280313742401),(21,1189726929152),(14,22008754667585),(16,347896823873)]
def qm36 : List (ℕ × ℕ) := [(15,5437145153),(18,1141985540),(14,71816152350785),(20,4398064341077),(18,69865898000),(21,1091573057),(16,85278785),(20,21563965505),(18,71468255826245),(18,71536979738705),(21,18092357),(20,1074024773),(22,18270409025),(18,347896811540),(21,5368988741),(20,343597454405)]
def qm37 : List (ℕ × ℕ) := [(14,68723949893),(16,68436293),(14,17610439721285),(15,4363387205),(16,68723949893),(14,280246681925),(14,17888538788165),(16,68791828805),(14,347896545605),(12,17610440704325),(10,4677240373313),(14,4677487821125),(14,279241032005),(13,17871363113285),(16,68740514117),(14,69797478725)]
def qm38 : List (ℕ × ℕ) := [(14,279173153093),(14,17609366192453),(23,5793911144708),(16,279241032005),(14,4677488099393),(14,1141965125),(13,17867132109125),(15,73283928389),(13,17868137759045),(13,17867064230213),(18,17888606945345),(14,17609434349633),(18,4467038638340),(13,17871363391553),(18,4677504603140),(20,85984285700)]
def qm39 : List (ℕ × ℕ) := [(21,279240261701),(19,4379132225),(22,86989881413),(18,17888538808580),(22,279178121537),(18,4467055658000),(21,349037413376),(12,4399125499985),(15,296353796177),(15,296370570305),(13,17936068641857),(19,4672941540608),(20,4741643961425),(15,297427550273),(21,1121003258177),(13,22282290335825)]
def qm40 : List (ℕ × ℕ) := [(8,17936051867729),(23,4678297321541),(8,17936052126785),(20,69793502468),(21,1117766554628),(21,74092659716),(22,18270667841),(18,71747428683845),(19,17867349181505),(18,71747428696385),(20,69793498433),(22,17196913985),(12,4399142274113),(21,69815244032),(22,74089250885),(18,71536996254785)]
def qm41 : List (ℕ × ℕ) := [(20,4466766255380),(20,87040214081),(13,17936051863877),(20,17264808005),(18,4677488099600),(16,17888606945345),(20,4484012971028),(14,68792107073),(19,73098346577),(19,4672941278273),(20,85984281665),(20,74092397633),(10,4399142289473),(15,70129041473),(19,4466783109392),(15,4694400368705)]
def qm42 : List (ℕ × ℕ) := [(12,4399192670273),(20,69811061825),(23,4677220700420),(20,4399138095185),(12,280314839105),(10,280264458305),(19,73098608912),(23,10191957393416),(12,35218731827525),(19,4947819186176),(20,103213433921),(19,554134685696),(16,71468323963010),(18,71470403420225),(12,35218799001665),(14,137447342210)]
def qm43 : List (ℕ × ℕ) := [(14,35218731827330),(16,137447342210),(15,8592031874),(18,136315010),(19,549789403136),(20,35659784),(18,153355280),(22,1074030080),(21,1118855760128),(21,73020760064),(18,281320493060),(18,281320505600),(21,4297351172),(22,1073766977),(18,68876764160),(21,1074005126)]
def qm44 : List (ℕ × ℕ) := [(8,17871427092545),(8,17871426027845),(14,17678089584965),(8,17871426027650),(18,71469329612930),(18,71468323963010),(16,71468392120385),(18,1210122305),(22,70867256324),(21,1116710379776),(16,4535762288705),(15,18176305791041),(14,4399388754050),(16,279173152898),(15,1141129346),(16,279189717122)]
def qm45 : List (ℕ × ℕ) := [(9,17868204802178),(18,4467038617730),(13,17869211566145),(22,103113032708),(21,283535245316),(23,4677219910148),(22,85916131844),(14,17678089584770),(18,1141964930),(14,35287455498305),(20,77317805060),(21,73052209664),(21,73018654850),(21,1116692549762),(18,70888064000),(18,279309205760)]
def qm46 : List (ℕ × ℕ) := [(12,4677223579778),(13,22282290331973),(8,17936051863877),(19,4471128391952),(18,68423765),(18,68723937365),(18,280246702340),(18,68792094740),(21,1090782533),(18,279173140565),(18,69797499140),(20,4317253892),(18,71468256071765),(20,68719744325),(18,68792090705),(18,68808868880)]
def qm47 : List (ℕ × ℕ) := [(22,1074025793),(21,1117782017345),(21,73019969540),(18,279189669185),(18,68723691845),(18,279172895045),(18,68436305),(18,68723949905),(18,68440340),(18,280246685765),(20,5390749700),(18,68723953940),(16,68440145),(20,5373182273),(18,69797744660),(18,280263476480)]
def qm48 : List (ℕ × ℕ) := [(21,1075057733),(20,4299428165),(21,4296298565),(18,68808623360),(18,347896807505),(20,18092357),(16,279173156945),(14,4399388758097),(15,1141133393),(14,4677504599105),(16,280314774593),(14,279257809985),(18,279189914705),(18,69814273280),(20,85966459973),(18,279257826560)]
def qm49 : List (ℕ × ℕ) := [(18,279257809985),(18,280246947860),(18,1142231060),(14,69797482577),(14,279173156945),(15,73300706369),(14,17609366196305),(14,1158743105),(16,279189721169),(13,17868137762897),(23,4677219647813),(18,69797482565),(18,279173157140),(20,5390745665),(18,279189673220),(14,348970352705)]
def qm50 : List (ℕ × ℕ) := [(18,348970352705),(15,296421163073),(20,1091588165),(14,347896823873),(18,347896824080),(14,1141968977),(13,17867064234065),(18,4677504599105),(18,280246698305),(14,17609382970433),(14,279241035857),(13,17871379891265),(16,279257874497),(18,279257814020),(16,279241035857),(13,17867081008193)]
def qm51 : List (ℕ × ℕ) := [(13,17871363117137),(14,17888606945345),(14,17678089863233),(14,17678089588817),(18,4677487824965),(21,279241052225),(16,71468323967057),(19,17867349443840),(18,347913340160),(18,68740465985),(16,68792107073),(18,68792107280),(18,279173153105),(18,69797495105),(20,17265070340),(18,71469329616965)]
def qm52 : List (ℕ × ℕ) := [(18,71468256084305),(18,17957262458945),(18,68740453445),(18,1142227025),(18,69797740625),(18,280246960400),(20,1091846465),(18,280263463940),(15,73351299137),(14,69797756993),(22,69793498181),(18,279258072080),(18,71468324225105),(21,1117783069952),(20,68737307717),(16,68740792385)]
def qm53 : List (ℕ × ℕ) := [(18,347913585680),(18,347964702785),(20,68737570052),(16,347964702785),(14,347964702785),(18,68740470020),(18,279189656645),(14,71748502487105),(14,22286853734465),(20,4467839747153),(18,4467038879825),(22,73015497029),(21,74109175040),(21,279241314308),(14,280246960193),(21,73019707457)]
def qm54 : List (ℕ × ℕ) := [(20,73018643525),(21,1117782279428),(18,279241293905),(18,68740715540),(14,17610439999553),(21,73018916933),(21,1116692811845),(14,279189931073),(13,17868154537025),(14,69814256705),(16,69814256705),(23,4677220438085),(13,17867132112977),(15,73283932241),(14,4677487824977),(16,68808671297)]
def qm55 : List (ℕ × ℕ) := [(14,17957262458945),(18,68808610820),(20,4399120531793),(18,279241297940),(21,4312023365),(14,1142243393),(20,73018905860),(9,17868204806225),(8,17871426031697),(16,4677555978305),(18,280314839105),(13,17867132387393),(14,280314839105),(10,17610457497665),(14,17610507878465),(18,280263722000)]
def qm56 : List (ℕ × ℕ) := [(19,4677286560833),(18,347913327620),(12,17610507878465),(16,347913388097),(12,4677223583825),(18,4677488083025),(20,4472138908688),(16,68723953745),(14,68440145),(14,280246685777),(15,4380165185),(14,68723953745),(14,17610439725137),(18,68740711505),(18,85201940),(20,69793240133)]
def qm57 : List (ℕ × ℕ) := [(21,1120987795460),(22,5369778497),(18,68808606785),(21,74093450240),(18,1141968965),(16,68740517969),(13,17867148887105),(20,4467839751188),(21,69798728708),(14,17889612595265),(18,68791832645),(14,68740727873),(14,17888538792017),(16,69865571393),(14,347896549457),(14,347913323585)]
def qm58 : List (ℕ × ℕ) := [(18,17888539050065),(18,347896561985),(19,279256777793),(18,71536979493185),(18,279189918740),(18,279241048385),(18,279241035845),(16,71468324241473),(18,279241052420),(18,4677555978305),(16,69797692481),(15,4363391057),(14,280263459905),(14,17888555566145),(14,71747428683857),(12,280247668817)]
def qm59 : List (ℕ × ℕ) := [(18,279189931280),(16,279189995585),(18,4746211491905),(18,71468323967045),(20,4466783818772),(18,69814256705),(18,69814260740),(20,4399138357520),(18,4467038621765),(20,4467840009488),(14,17888539066433),(18,4677487841540),(21,280314004484),(14,17679163392065),(18,4678561628225),(13,17868138037313)]
def qm60 : List (ℕ × ℕ) := [(14,4677555978305),(16,4467038896193),(18,4467038896400),(20,73036469252),(21,1121003520260),(16,1142178881),(14,17610456499265),(12,17610440708177),(12,17610457482305),(18,69814518800),(15,17884315385921),(22,85916390660),(14,71747428958273),(21,73035694340),(18,4677487837505),(20,69811065860)]
def qm61 : List (ℕ × ℕ) := [(18,279241310480),(16,279241310273),(14,279241310273),(18,69865652480),(13,17936051867729),(18,347913323585),(18,69797757200),(20,1091850500),(18,280263459905),(18,347896566020),(20,4316991557),(18,71536979480645),(18,1142243600),(18,280246943825),(18,69865639940),(18,347896549445)]
def qm62 : List (ℕ × ℕ) := [(21,1091835140),(18,68791849220),(18,17888538792005),(21,69798466625),(20,4398064603412),(14,4399389032513),(14,4746211491905),(18,71469329875025),(21,1116709327169),(18,69865635905),(22,86990144516),(14,69865635905),(21,73035432257),(14,4678561628225),(15,74357686337),(8,35734127903045)]
def qm63 : List (ℕ × ℕ) := [(16,136315205),(14,35218731827525),(16,137447342405),(15,8592032069),(23,5793910882373),(23,4956392259653),(16,136319057),(12,35218731831377),(16,1210057793),(14,68436098),(14,71747428679810),(12,280247664770),(20,1109413892),(20,8598327365),(18,136335620),(18,70871547920)]
def qm64 : List (ℕ × ℕ) := [(21,1075848257),(18,17888538787970),(19,18142227089408),(18,68740728080),(18,68791845185),(16,68791832657)]

def quadMarkBlocks : List (List (ℕ × ℕ)) := [
  qm0,qm1,qm2,qm3,qm4,qm5,qm6,qm7,qm8,qm9,qm10,qm11,qm12,qm13,qm14,qm15,qm16,qm17,qm18,qm19,qm20,qm21,qm22,qm23,qm24,qm25,qm26,qm27,qm28,qm29,qm30,qm31,qm32,qm33,qm34,qm35,qm36,qm37,qm38,qm39,qm40,qm41,qm42,qm43,qm44,qm45,qm46,qm47,qm48,qm49,qm50,qm51,qm52,qm53,qm54,qm55,qm56,qm57,qm58,qm59,qm60,qm61,qm62,qm63,qm64]

def quadMarks : List (ℕ × ℕ) := quadMarkBlocks.flatten

end Chroma.Board
end

/- QuadGrow -/
section
/-! Grow a cubic multigraph in discovery order. The untouched vertices have
residual degree three. They may be ordered by decreasing multiplicity at
the current vertex without changing any of the rows already constructed. -/
namespace Chroma.Board.Quad

abbrev Tri := List (List ℕ)

def picks : ℕ → ℕ → List ℕ → List (List ℕ)
  | h, _, [] => if h = 0 then [[]] else []
  | h, m, d::ds => (List.range (min m (min h d) + 1)).flatMap fun a =>
    (picks (h-a) (if d = 3 then a else 3) ds).map (a :: ·)

def grow : ℕ → List ℕ → List Tri
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, h::d => (picks h 3 d).flatMap fun r =>
    (grow n (List.zipWith (· - ·) d r)).map (r :: ·)

variable {A : Type}

def tri (w : A → A → ℕ) : List A → Tri
  | [] => []
  | x :: l => l.map (w x) :: tri w l

def deg (w : A → A → ℕ) (l : List A) (x : A) := (l.map (w x)).sum

private theorem picks_map {d f : A → ℕ} {l : List A} {m : ℕ}
    (hd : ∀ y ∈ l, f y ≤ d y ∧ d y ≤ 3)
    (hm : ∀ y ∈ l, f y ≤ m)
    (hs : l.Pairwise (fun a b => d a = 3 → f b ≤ f a)) :
    l.map f ∈ picks (l.map f).sum m (l.map d) := by
  induction l generalizing m with
  | nil => simp [picks]
  | cons x l ih =>
    obtain ⟨hx,hh⟩ := hd x (.head _)
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    rw [List.map_cons,List.sum_cons,List.map_cons,picks,List.mem_flatMap]
    refine ⟨f x,List.mem_range.mpr ?_,List.mem_map.mpr ⟨l.map f,?_,rfl⟩⟩
    · have := hm x (.head _)
      omega
    · rw [Nat.add_sub_cancel_left]
      refine ih (fun y hy => hd _ (.tail x hy)) (fun y hy => ?_) hb
      obtain ⟨h,h'⟩ := hd y (.tail x hy)
      split
      · exact ha _ hy ‹_›
      · omega

private theorem segregate (f : A → ℕ) (l : List A) :
    ∃ e u : List A, (e ++ u).Perm l ∧ (∀ y ∈ e, 0 < f y) ∧
      e.Pairwise (fun a b => f b ≤ f a) ∧ (∀ y ∈ u, f y = 0) := by
  let b := fun x => decide (0 < f x)
  let cmp := fun x y => decide (f y ≤ f x)
  let m := l.mergeSort cmp
  have hp : m.Pairwise (fun x y => f y ≤ f x) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp,decide_eq_true_eq]; intros; omega)
      (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) l
    simpa only [cmp,decide_eq_true_eq] using h
  refine ⟨m.filter b,m.filter (fun x => !b x),
    (List.filter_append_perm b m).trans (List.mergeSort_perm _ _),
    fun y hy => by have : b y = true := (List.mem_filter.mp hy).2; exact of_decide_eq_true this,hp.filter _,fun y hy => ?_⟩
  have he := (List.mem_filter.mp hy).2
  simp only [b,Bool.not_eq_true',decide_eq_false_iff_not] at he
  omega

private theorem ordered {d f : A → ℕ} {s e t : List A}
    (hs : ∀ y ∈ s, d y < 3) (he : e.Pairwise (fun a b => f b ≤ f a))
    (ht : ∀ y ∈ t, f y = 0) :
    (s ++ e ++ t).Pairwise (fun a b => d a = 3 → f b ≤ f a) := by
  rw [List.append_assoc]
  induction s with
  | cons x s ih =>
    rw [List.cons_append,List.pairwise_cons]
    exact ⟨fun _ _ h => (Nat.ne_of_lt (hs x (.head _)) h).elim,
      ih (fun _ h => hs _ (.tail _ h))⟩
  | nil =>
    rw [List.nil_append]
    induction e with
    | cons x e ih =>
      rw [List.cons_append,List.pairwise_cons]
      obtain ⟨ha,hb⟩ := List.pairwise_cons.mp he
      refine ⟨fun y hy _ => ?_,ih hb⟩
      rcases List.mem_append.mp hy with h|h
      · exact ha y h
      · rw [ht y h]; omega
    | nil =>
      rw [List.nil_append]
      induction t with
      | nil => exact .nil
      | cons x t ih =>
        rw [List.pairwise_cons]
        exact ⟨fun y hy _ => by rw [ht y (.tail x hy)]; omega,ih (fun _ h => ht _ (.tail _ h))⟩

def Accessible (w : A → A → ℕ) (n : ℕ) (l : List A) : Prop :=
  tri w l ∈ grow n (l.map (deg w l))

private theorem enter {w : A → A → ℕ} {x : A} {l : List A} {n : ℕ}
    (sym : ∀ a b, w a b = w b a) (loop : ∀ a, w a a = 0)
    (hd : ∀ y ∈ l, deg w (x :: l) y ≤ 3)
    (hs : l.Pairwise (fun a b => deg w (x :: l) a = 3 → w x b ≤ w x a))
    (ha : Accessible w n l) : Accessible w (n+1) (x :: l) := by
  have bound (y : A) (hy : y ∈ l) : w x y ≤ deg w (x :: l) y ∧ deg w (x :: l) y ≤ 3 := by
    refine ⟨?_,hd _ hy⟩
    rw [deg,List.map_cons,List.sum_cons,sym x]
    omega
  have zip : List.zipWith (· - ·) (l.map (deg w (x :: l))) (l.map (w x)) = l.map (deg w l) := by
    have aux (t : List A) :
        List.zipWith (· - ·) (t.map (deg w (x :: l))) (t.map (w x)) = t.map (deg w l) := by
      induction t with
      | nil => rfl
      | cons y t ih =>
        rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,List.map_cons,ih,
          deg,List.map_cons,List.sum_cons,sym x,Nat.add_sub_cancel_left]
        rfl
    exact aux _
  have first : deg w (x :: l) x = (l.map (w x)).sum := by
    rw [deg,List.map_cons,List.sum_cons,loop,zero_add]
  rw [Accessible,tri,List.map_cons,grow,List.mem_flatMap,first]
  refine ⟨l.map (w x),picks_map bound (fun y hy => (bound _ hy).1.trans (hd _ hy)) hs,
    List.mem_map.mpr ⟨tri w l,?_,rfl⟩⟩
  rw [zip]
  exact ha

private theorem degrees {a b : List A} (w : A → A → ℕ) (h : a.Perm b) : deg w a = deg w b :=
  funext fun x => (h.map (w x)).sum_eq

private theorem grow_aux (w : A → A → ℕ) (sym : ∀ a b, w a b = w b a)
    (loop : ∀ a, w a a = 0) (n : ℕ) (s t : List A)
    (hn : (s ++ t).length = n)
    (hs : ∀ y ∈ s, deg w (s ++ t) y < 3)
    (ht : ∀ y ∈ t, deg w (s ++ t) y = 3) :
    ∃ z : List A, z.Perm t ∧ Accessible w n (s ++ z) := by
  induction n generalizing s t with
  | zero =>
    simp only [List.length_append,Nat.add_eq_zero_iff,List.length_eq_zero_iff] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact ⟨[],.nil,by simp [Accessible,tri,grow]⟩
  | succ n ih =>
    have step (x : A) (s t : List A)
        (hn : (s ++ t).length = n)
        (hs : ∀ y ∈ s, deg w (x :: (s ++ t)) y < 3)
        (ht : ∀ y ∈ t, deg w (x :: (s ++ t)) y = 3) :
        ∃ z : List A, z.Perm t ∧ Accessible w (n+1) (x :: (s ++ z)) := by
      obtain ⟨e,u,hperm,hpos,hord,hzero⟩ := segregate (w x) t
      have hp : (s ++ e ++ u).Perm (s ++ t) := by
        rw [List.append_assoc]; exact hperm.append_left s
      have sub (y : A) : w x y + deg w (s ++ e ++ u) y = deg w (x :: (s ++ t)) y := by
        rw [← degrees w (hp.cons x),deg,deg,List.map_cons,List.sum_cons,sym x]
      have hd : ∀ y ∈ s ++ e, deg w (s ++ e ++ u) y < 3 := by
        intro y hy
        have := sub y
        rcases List.mem_append.mp hy with h|h
        · have := hs y h; omega
        · have := ht y (hperm.mem_iff.mp (List.mem_append_left _ h))
          have := hpos y h
          omega
      have hu : ∀ y ∈ u, deg w (s ++ e ++ u) y = 3 := by
        intro y hy
        have := sub y
        rw [hzero y hy,zero_add] at this
        exact this.trans (ht y (hperm.mem_iff.mp (List.mem_append_right _ hy)))
      obtain ⟨z,hz,ha⟩ := ih (s ++ e) u (hp.length_eq.trans hn) hd hu
      have hz' : (e ++ z).Perm t := (hz.append_left e).trans hperm
      have hp' := (hz.append_left (s ++ e)).trans hp
      refine ⟨e ++ z,hz',?_⟩
      rw [← List.append_assoc]
      refine enter sym loop ?_ ?_ ha
      · intro y hy
        rw [degrees w (hp'.cons x)]
        rcases List.mem_append.mp (hp'.mem_iff.mp hy) with h|h
        · exact (hs y h).le
        · exact (ht y h).le
      · rw [degrees w (hp'.cons x)]
        exact ordered hs hord (fun y hy => hzero y (hz.mem_iff.mp hy))
    cases s with
    | cons x a =>
      rw [List.cons_append,List.length_cons] at hn
      exact step x a t (Nat.succ.inj hn) (fun y hy => hs y (.tail _ hy)) ht
    | nil =>
      rw [List.nil_append] at hn ht
      cases t with
      | nil => contradiction
      | cons x a =>
        obtain ⟨z,hz,ha⟩ := step x [] a (Nat.succ.inj hn) (by simp)
          (fun y hy => ht y (.tail _ hy))
        exact ⟨x :: z,hz.cons x,ha⟩

theorem grow_complete (w : A → A → ℕ) (sym : ∀ a b, w a b = w b a)
    (loop : ∀ a, w a a = 0) (l : List A)
    (hd : ∀ y ∈ l, deg w l y = 3) :
    ∃ z : List A, z.Perm l ∧ tri w z ∈ grow l.length (List.replicate l.length 3) := by
  obtain ⟨z,hz,ha⟩ := grow_aux w sym loop l.length [] l rfl (by simp) hd
  change Accessible w l.length z at ha
  have e : z.map (deg w z) = z.map (fun _ => 3) := by
    rw [degrees w hz]
    exact List.map_congr_left (fun y hy => hd y (hz.mem_iff.mp hy))
  rw [Accessible,e,List.map_const',hz.length_eq] at ha
  exact ⟨z,hz,ha⟩

end Chroma.Board.Quad
end

/- QuadTally -/
section
/-! Weighted enumeration with repetition. The first coordinate is
the chart code and the second coordinate checks simultaneous bounds. -/
namespace Chroma.Board.QuadMark
open Finset

abbrev Weight := ℕ × ℕ

def suffix (f : Weight → List Weight → List ℕ) : List Weight → List ℕ
  | [] => []
  | x :: l => f x (x :: l) ++ suffix f l

def tally (m : ℕ) : ℕ → List Weight → Weight → List ℕ
  | 0, _, z => bif z.2 &&& m == m then [z.1] else []
  | n+1, l, z => suffix (fun x s => tally m n s (z.1+x.1,z.2+x.2)) l

private theorem split_sum {s : Finset ℕ} {w : ℕ → ℕ} {k : ℕ}
    (hk : k ∈ s) (hw : 0 < w k) (f : ℕ → ℕ) :
    (∑ i ∈ s, w i * f i) =
      f k + ∑ i ∈ s, (w i - if i = k then 1 else 0) * f i := by
  calc
    _ = ∑ i ∈ s, ((if i = k then f k else 0) +
        (w i - if i = k then 1 else 0) * f i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = k
      · subst i
        rw [ite_eq_left rfl,ite_eq_left rfl,Nat.sub_mul,one_mul]
        have := Nat.mul_le_mul_right (f k) hw
        omega
      rw [ite_eq_right h,ite_eq_right h,Nat.sub_zero,zero_add]
    _ = _ := by rw [sum_add_distrib,sum_ite_eq',ite_eq_left hk]

theorem tally_mem {s : Finset ℕ} {w : ℕ → ℕ} {f : ℕ → Weight}
    {n m : ℕ} {l : List Weight} {z : Weight} {x y : ℕ}
    (hn : ∑ i ∈ s, w i = n) (hc : ∀ i ∈ s, 0 < w i → f i ∈ l)
    (hx : x = z.1 + ∑ i ∈ s, w i * (f i).1)
    (hy : y = z.2 + ∑ i ∈ s, w i * (f i).2)
    (hm : y &&& m = m) : x ∈ tally m n l z := by
  induction n generalizing w l z with
  | zero =>
    have hw (i : ℕ) (hi : i ∈ s) : w i = 0 := by
      have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
      omega
    rw [sum_eq_zero (fun i hi => by rw [hw i hi,zero_mul]),add_zero] at hx hy
    subst x y
    rw [tally,beq_iff_eq.mpr hm]
    exact List.mem_singleton_self _
  | succ n ih =>
    rw [tally]
    induction l with
    | nil =>
      have hz : (∑ i ∈ s, w i) = 0 := by
        apply sum_eq_zero
        intro i hi
        exact Nat.eq_zero_of_not_pos (fun hp => List.not_mem_nil (hc i hi hp))
      omega
    | cons a l il =>
      rw [suffix,List.mem_append]
      by_cases h : ∀ i ∈ s, 0 < w i → f i ∈ l
      · exact .inr (il h)
      push Not at h
      obtain ⟨k,hk,hp,hk'⟩ := h
      have he := (List.mem_cons.mp (hc k hk hp)).resolve_right hk'
      subst a
      let w' := fun i => w i - if i = k then 1 else 0
      have hn' : ∑ i ∈ s, w' i = n := by
        have hh := split_sum (w := w) hk hp (fun _ => 1)
        simp only [mul_one,hn] at hh
        unfold w'
        omega
      refine .inl (ih (z := (z.1+(f k).1,z.2+(f k).2)) hn' ?_ ?_ ?_)
      · intro i hi hp'
        apply hc i hi
        unfold w' at hp'
        omega
      · rw [hx,split_sum hk hp,← add_assoc]
      · rw [hy,split_sum hk hp,← add_assoc]

def atMark (r : ℕ) : ℕ × ℕ :=
  ((quadMarkBlocks[r/16]?.getD [])[r % 16]?.getD (99,0))

private theorem atMark_mem {r j x : ℕ} (hj : j < 99) (hr : atMark r = (j,x)) :
    (j,x) ∈ quadMarks := by
  unfold quadMarks
  unfold atMark at hr
  cases he : quadMarkBlocks[r/16]? with
  | none =>
    rw [he] at hr
    change (99,0) = (j,x) at hr
    have := (Prod.mk.inj hr).1
    omega
  | some a =>
    rw [he] at hr
    change a[r % 16]?.getD (99,0) = (j,x) at hr
    cases ha : a[r % 16]? with
    | none =>
      rw [ha] at hr
      have := (Prod.mk.inj hr).1
      omega
    | some v =>
      rw [ha] at hr
      change v = (j,x) at hr
      subst v
      exact List.mem_flatten.mpr ⟨a,List.mem_of_getElem? he,List.mem_of_getElem? ha⟩

def lookup (j : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, r :: rs => atMark r == (j,x) && lookup j xs rs

theorem lookup_mem {j x : ℕ} {xs rs : List ℕ}
    (hj : j < 99) (he : lookup j xs rs = true) (hx : x ∈ xs) :
    (j,x) ∈ quadMarks := by
  induction xs generalizing rs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [lookup,Bool.and_eq_true,beq_iff_eq] at he
      rcases List.mem_cons.mp hx with rfl|hx
      · exact atMark_mem hj he.1
      exact ih he.2 hx

end Chroma.Board.QuadMark
end

/- OSBook -/
section
namespace Chroma.OS

structure Source where
  vertices : Finset ℕ
  mask : ℕ
  off : List ℕ

structure Core where
  table : Table
  edges : List (ℕ × ℕ)
  sources : List Source

def ringCore0 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,7],[2,6,7],[3,5,7],[4,5,6]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,7),(6,7)],
   [⟨{3,4},64,[]⟩]⟩

def ringCore1 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,7],[2,6,8],[3,5,9],[4,8,9],[5,7,9],[6,7,8]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,8),(6,9),(7,8),(7,9),(8,9)],
   [⟨{0,1,2,3,5},47,[0,2,9,14,35,36]⟩]⟩

def ringCore2 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,6],[1,7,9],[3,7,9],[2,3,8],[4,5,8],[6,7,9],[4,5,8]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,6),(4,7),(4,9),(5,7),(5,9),(6,8),(7,8),(8,9)],
   [⟨{0,1,2,3,4},31,[0,1,10,13,19,20]⟩,⟨{1,4,7,9},784,[0]⟩]⟩

def ringCore3 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,6,8],[3,7,8],[2,4,9],[3,5,9],[4,5,9],[6,7,8]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,6),(4,8),(5,7),(5,8),(6,9),(7,9),(8,9)],
   [⟨{0,1,2,3,4},31,[0,1,10,13,19,20]⟩]⟩

def ringCore4 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,7,8],[3,6,8],[2,5,9],[3,4,9],[4,5,9],[6,7,8]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,7),(4,8),(5,6),(5,8),(6,9),(7,9),(8,9)],
   [⟨{0,1,2,3,4},31,[0,1,10,13,19,20]⟩,⟨{0,1,2,4,6},59,[0,3,8,26,41,48]⟩,⟨{0,3,5,7},196,[0]⟩,⟨{1,4,7,8},784,[0]⟩]⟩

def ringCore5 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,7],[0,5,6],[1,5,8],[3,4,6],[3,5,9],[2,8,9],[4,7,9],[6,7,8]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,7),(3,5),(3,6),(4,5),(4,8),(5,6),(6,9),(7,8),(7,9),(8,9)],
   [⟨{0,1,2,3,7},47,[0,2,9,14,35,36]⟩,⟨{1,4,5,8},784,[0]⟩]⟩

def ringCore6 : Core :=
  ⟨[[1,2,3],[0,4,6],[0,4,7],[0,5,6],[1,2,8],[3,7,8],[1,3,9],[2,5,9],[4,5,9],[6,7,8]],
   [(0,1),(0,2),(0,3),(1,4),(1,6),(2,4),(2,7),(3,5),(3,6),(4,8),(5,7),(5,8),(6,9),(7,9),(8,9)],
   [⟨{0,1,2,3},7,[0]⟩,⟨{0,2,4,7},98,[0]⟩]⟩

def ringCore7 : Core :=
  ⟨[[1,2,3],[0,5,9],[0,6,9],[0,5,7],[6,7,9],[1,3,8],[2,4,8],[3,4,8],[5,6,7],[1,2,4]],
   [(0,1),(0,2),(0,3),(1,5),(1,9),(2,6),(2,9),(3,5),(3,7),(4,6),(4,7),(4,9),(5,8),(6,8),(7,8)],
   [⟨{0,1,2,3},7,[0]⟩]⟩

def ringCore8 : Core :=
  ⟨[[1,2,8],[0,4,7],[0,5,9],[5,7,9],[1,6,8],[2,3,6],[4,5,9],[1,3,8],[0,4,7],[2,3,6]],
   [(0,1),(0,2),(0,8),(1,4),(1,7),(2,5),(2,9),(3,5),(3,7),(3,9),(4,6),(4,8),(5,6),(6,9),(7,8)],
   [⟨{0,1,2,8},7,[0]⟩]⟩

def ringCore9 : Core :=
  ⟨[[1,2,9],[0,3,4],[0,3,5],[1,2,6],[1,7,9],[2,8,9],[3,7,8],[4,6,8],[5,6,7],[0,4,5]],
   [(0,1),(0,2),(0,9),(1,3),(1,4),(2,3),(2,5),(3,6),(4,7),(4,9),(5,8),(5,9),(6,7),(6,8),(7,8)],
   [⟨{0,1,2,9},7,[0]⟩,⟨{1,2,3,6},168,[0]⟩,⟨{3,4,6,7,8},29056,[0,384,4096,12544,20608,24576]⟩]⟩

def ringCore10 : Core :=
  ⟨[[1,2,9],[0,3,6],[0,4,5],[1,5,9],[2,6,7],[2,3,8],[1,4,8],[4,8,9],[5,6,7],[0,3,7]],
   [(0,1),(0,2),(0,9),(1,3),(1,6),(2,4),(2,5),(3,5),(3,9),(4,6),(4,7),(5,8),(6,8),(7,8),(7,9)],
   [⟨{0,1,3,6},25,[0]⟩,⟨{0,2,4,5},98,[0]⟩]⟩

def ringCore11 : Core :=
  ⟨[[1,2,9],[0,5,8],[0,3,4],[2,4,8],[2,3,7],[1,6,7],[5,7,9],[4,5,6],[1,3,9],[0,6,8]],
   [(0,1),(0,2),(0,9),(1,5),(1,8),(2,3),(2,4),(3,4),(3,8),(4,7),(5,6),(5,7),(6,7),(6,9),(8,9)],
   [⟨{0,2,3,4,8},482,[0,32,162,192,258,352]⟩,⟨{0,2,3,4,7},738,[0,64,160,194,514,608]⟩]⟩

def ringCore12 : Core :=
  ⟨[[1,2,9],[0,5,9],[0,4,6],[4,7,9],[2,3,5],[1,4,8],[2,7,8],[3,6,8],[5,6,7],[0,1,3]],
   [(0,1),(0,2),(0,9),(1,5),(1,9),(2,4),(2,6),(3,4),(3,7),(3,9),(4,5),(5,8),(6,7),(6,8),(7,8)],
   [⟨{0,2,4,6},98,[0]⟩]⟩

def ringCore13 : Core :=
  ⟨[[1,3,4],[0,5,8],[4,8,9],[0,7,9],[0,2,6],[1,6,9],[4,5,7],[3,6,8],[1,2,7],[2,3,5]],
   [(0,1),(0,3),(0,4),(1,5),(1,8),(2,4),(2,8),(2,9),(3,7),(3,9),(4,6),(5,6),(5,9),(6,7),(7,8)],
   [⟨{0,1,3,4},7,[0]⟩]⟩

def ringCore14 : Core :=
  ⟨[[1,3,9],[0,2,5],[1,6,9],[0,5,7],[6,7,9],[1,3,8],[2,4,8],[3,4,8],[5,6,7],[0,2,4]],
   [(0,1),(0,3),(0,9),(1,2),(1,5),(2,6),(2,9),(3,5),(3,7),(4,6),(4,7),(4,9),(5,8),(6,8),(7,8)],
   [⟨{0,1,3,9},7,[0]⟩]⟩

def ringCore15 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,7],[2,6,8],[3,5,9],[4,8,10],[5,7,11],[6,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,8),(6,9),(7,8),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{2,5,6,8},1568,[0]⟩]⟩

def ringCore16 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,8],[2,6,9],[3,5,10],[8,9,10],[4,7,11],[5,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,8),(5,6),(5,9),(6,10),(7,8),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,5,6,9},1568,[0]⟩,⟨{3,5,6,10},2688,[0]⟩]⟩

def ringCore17 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,8],[2,7,9],[3,8,10],[5,9,10],[4,6,11],[5,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,8),(5,7),(5,9),(6,8),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{3,6,8,10},6272,[0]⟩]⟩

def ringCore18 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,9],[2,7,8],[3,7,8],[5,6,10],[5,6,11],[4,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,9),(5,7),(5,8),(6,7),(6,8),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{2,5,7,8},1568,[0]⟩,⟨{3,6,7,8},6272,[0]⟩]⟩

def ringCore19 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,9],[2,7,8],[3,7,10],[5,6,8],[5,7,11],[4,10,11],[6,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,9),(5,7),(5,8),(6,7),(6,10),(7,8),(8,11),(9,10),(9,11),(10,11)],
   [⟨{2,5,6,7,8},11808,[0,512,2080,3584,8736,9216]⟩,⟨{4,6,9,10,11},233728,[0,4352,32768,102400,164096,196608]⟩]⟩

def ringCore20 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,8],[1,3,9],[2,6,8],[5,7,10],[6,9,10],[3,5,11],[4,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,8),(4,9),(5,6),(5,8),(6,7),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,5,6,8},1568,[0]⟩]⟩

def ringCore21 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,8],[1,6,9],[2,7,8],[3,4,10],[5,9,10],[3,5,11],[4,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,8),(4,6),(4,9),(5,7),(5,8),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{3,4,6,10},4416,[0]⟩]⟩

def ringCore22 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,4,5],[1,3,8],[3,7,8],[2,7,9],[5,6,10],[4,5,11],[6,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,4),(3,5),(4,8),(5,7),(5,8),(6,7),(6,9),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{3,5,7,8},1664,[0]⟩,⟨{4,5,8,11},17664,[0]⟩]⟩

def ringCore23 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,4,5],[1,3,8],[3,7,8],[2,9,11],[5,9,11],[4,5,10],[6,7,10],[8,9,11],[6,7,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,4),(3,5),(4,8),(5,7),(5,8),(6,9),(6,11),(7,9),(7,11),(8,10),(9,10),(10,11)],
   [⟨{3,5,7,8},1664,[0]⟩]⟩

def ringCore24 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,4,5],[1,3,9],[3,7,8],[2,7,10],[5,6,8],[5,7,11],[4,10,11],[6,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,4),(3,5),(4,9),(5,7),(5,8),(6,7),(6,10),(7,8),(8,11),(9,10),(9,11),(10,11)],
   [⟨{0,1,2,3,6},47,[0,2,9,14,35,36]⟩,⟨{3,5,6,7,8},11904,[0,512,2176,3584,8832,9216]⟩]⟩

def ringCore25 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,5,8],[3,4,8],[2,9,11],[3,9,11],[4,5,10],[6,7,10],[8,9,11],[6,7,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,5),(4,8),(5,8),(6,9),(6,11),(7,9),(7,11),(8,10),(9,10),(10,11)],
   [⟨{0,1,2,3,6},47,[0,2,9,14,35,36]⟩,⟨{3,7,9,11},24704,[0]⟩]⟩

def ringCore26 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,5,8],[3,4,9],[2,8,10],[3,9,10],[4,6,11],[5,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,5),(4,8),(5,9),(6,8),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{3,4,5,9},1344,[0]⟩]⟩

def ringCore27 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,5,8],[3,4,9],[2,9,10],[3,8,10],[4,7,11],[5,6,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,5),(4,8),(5,9),(6,9),(6,10),(7,8),(7,10),(8,11),(9,11),(10,11)],
   [⟨{3,4,5,9},1344,[0]⟩]⟩

def ringCore28 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,6],[0,5,7],[1,7,8],[3,6,8],[2,5,9],[3,4,10],[4,5,11],[6,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,6),(3,5),(3,7),(4,7),(4,8),(5,6),(5,8),(6,9),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{1,4,7,8},784,[0]⟩]⟩

def ringCore29 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,7],[0,6,8],[1,5,9],[4,6,8],[3,5,10],[2,9,10],[3,5,11],[4,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,7),(3,6),(3,8),(4,5),(4,9),(5,6),(5,8),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{4,5,6,8},3328,[0]⟩,⟨{4,7,9,11},74240,[0]⟩]⟩

def ringCore30 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,8],[0,5,9],[1,6,10],[3,7,8],[4,7,9],[5,6,10],[2,5,11],[3,6,11],[4,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,8),(3,5),(3,9),(4,6),(4,10),(5,7),(5,8),(6,7),(6,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{3,5,7,8},3136,[0]⟩]⟩

def ringCore31 : Core :=
  ⟨[[1,2,3],[0,3,4],[0,5,7],[0,1,8],[1,6,9],[2,6,8],[4,5,10],[2,9,10],[3,5,11],[4,7,11],[6,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,3),(1,4),(2,5),(2,7),(3,8),(4,6),(4,9),(5,6),(5,8),(6,10),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,5,6,8},3104,[0]⟩]⟩

def ringCore32 : Core :=
  ⟨[[1,2,3],[0,3,4],[0,5,7],[0,1,9],[1,6,8],[2,6,10],[4,5,8],[2,9,10],[4,6,11],[3,7,11],[5,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,3),(1,4),(2,5),(2,7),(3,9),(4,6),(4,8),(5,6),(5,10),(6,8),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,7,9,10},24640,[0]⟩]⟩

def ringCore33 : Core :=
  ⟨[[1,2,3],[0,3,4],[0,5,7],[0,1,9],[1,6,10],[2,6,8],[4,5,8],[2,9,10],[5,6,11],[3,7,11],[4,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,3),(1,4),(2,5),(2,7),(3,9),(4,6),(4,10),(5,6),(5,8),(6,8),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{0,1,2,3,4},31,[0,1,11,12,18,21]⟩,⟨{2,7,9,10},24640,[0]⟩]⟩

def ringCore34 : Core :=
  ⟨[[1,2,3],[0,4,5],[0,6,7],[0,4,8],[1,3,9],[1,6,10],[2,5,8],[2,9,10],[3,6,11],[4,7,11],[5,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,4),(3,8),(4,9),(5,6),(5,10),(6,8),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,5,6,8},5152,[0]⟩]⟩

def ringCore35 : Core :=
  ⟨[[1,2,3],[0,4,5],[0,6,7],[0,4,9],[1,3,8],[1,6,10],[2,5,8],[2,9,10],[4,6,11],[3,7,11],[5,7,11],[8,9,10]],
   [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,4),(3,9),(4,8),(5,6),(5,10),(6,8),(7,9),(7,10),(8,11),(9,11),(10,11)],
   [⟨{2,5,6,8},5152,[0]⟩]⟩

def ringCore36 : Core :=
  ⟨[[1,2,3],[0,4,11],[0,3,6],[0,2,7],[1,5,8],[4,7,11],[2,8,9],[3,5,10],[4,6,10],[6,10,11],[7,8,9],[1,5,9]],
   [(0,1),(0,2),(0,3),(1,4),(1,11),(2,3),(2,6),(3,7),(4,5),(4,8),(5,7),(5,11),(6,8),(6,9),(7,10),(8,10),(9,10),(9,11)],
   [⟨{4,5,7,11},3328,[0]⟩]⟩

def ringCore37 : Core :=
  ⟨[[1,2,3],[0,5,11],[0,6,11],[0,5,7],[6,7,11],[1,3,8],[2,4,9],[3,4,10],[5,9,10],[6,8,10],[7,8,9],[1,2,4]],
   [(0,1),(0,2),(0,3),(1,5),(1,11),(2,6),(2,11),(3,5),(3,7),(4,6),(4,7),(4,11),(5,8),(6,9),(7,10),(8,9),(8,10),(9,10)],
   [⟨{0,3,5,7},388,[0]⟩]⟩

def ringCore38 : Core :=
  ⟨[[1,2,4],[0,3,5],[0,4,7],[1,5,6],[0,2,8],[1,3,9],[3,7,8],[2,6,10],[4,6,11],[5,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,4),(1,3),(1,5),(2,4),(2,7),(3,5),(3,6),(4,8),(5,9),(6,7),(6,8),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{0,2,4,7,8},614,[0,6,32,100,546,576]⟩]⟩

def ringCore39 : Core :=
  ⟨[[1,2,4],[0,3,6],[0,4,5],[1,5,7],[0,2,8],[2,3,9],[1,7,8],[3,6,10],[4,6,11],[5,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,4),(1,3),(1,6),(2,4),(2,5),(3,5),(3,7),(4,8),(5,9),(6,7),(6,8),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{0,2,4,5,8},614,[0,6,32,100,546,576]⟩]⟩

def ringCore40 : Core :=
  ⟨[[1,2,6],[0,4,6],[0,5,7],[4,5,7],[1,3,8],[2,3,8],[0,1,9],[2,3,10],[4,5,11],[6,10,11],[7,9,11],[8,9,10]],
   [(0,1),(0,2),(0,6),(1,4),(1,6),(2,5),(2,7),(3,4),(3,5),(3,7),(4,8),(5,8),(6,9),(7,10),(8,11),(9,10),(9,11),(10,11)],
   [⟨{3,4,5,7},896,[0]⟩]⟩

def ringCore41 : Core :=
  ⟨[[1,2,10],[0,4,9],[0,3,6],[2,6,9],[1,7,11],[7,10,11],[2,3,8],[4,5,8],[6,7,11],[1,3,10],[0,5,9],[4,5,8]],
   [(0,1),(0,2),(0,10),(1,4),(1,9),(2,3),(2,6),(3,6),(3,9),(4,7),(4,11),(5,7),(5,10),(5,11),(6,8),(7,8),(8,11),(9,10)],
   [⟨{0,1,4,9},25,[0]⟩]⟩

def ringCore42 : Core :=
  ⟨[[1,2,11],[0,3,4],[0,7,11],[1,5,7],[1,6,8],[3,6,9],[4,5,9],[2,3,10],[4,10,11],[5,6,10],[7,8,9],[0,2,8]],
   [(0,1),(0,2),(0,11),(1,3),(1,4),(2,7),(2,11),(3,5),(3,7),(4,6),(4,8),(5,6),(5,9),(6,9),(7,10),(8,10),(8,11),(9,10)],
   [⟨{0,1,3,4},25,[0]⟩]⟩

def ringCore43 : Core :=
  ⟨[[1,2,11],[0,3,10],[0,6,10],[1,4,7],[3,8,11],[6,7,8],[2,5,9],[3,5,9],[4,5,9],[6,7,8],[1,2,11],[0,4,10]],
   [(0,1),(0,2),(0,11),(1,3),(1,10),(2,6),(2,10),(3,4),(3,7),(4,8),(4,11),(5,6),(5,7),(5,8),(6,9),(7,9),(8,9),(10,11)],
   [⟨{1,3,4,7},392,[0]⟩]⟩

def ringCore44 : Core :=
  ⟨[[1,10,11],[0,2,5],[1,5,9],[6,9,11],[7,9,10],[1,2,8],[3,8,11],[4,8,10],[5,6,7],[2,3,4],[0,4,7],[0,3,6]],
   [(0,1),(0,10),(0,11),(1,2),(1,5),(2,5),(2,9),(3,6),(3,9),(3,11),(4,7),(4,9),(4,10),(5,8),(6,8),(6,11),(7,8),(7,10)],
   [⟨{0,1,2,5,9},121,[0,8,41,48,65,88]⟩]⟩

def ringCore45 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,7],[2,6,8],[3,5,11],[4,9,10],[5,9,12],[7,8,10],[7,9,13],[6,12,13],[8,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,8),(6,11),(7,9),(7,10),(8,9),(8,12),(9,10),(10,13),(11,12),(11,13),(12,13)],
   [⟨{2,5,6,8},1568,[0]⟩]⟩

def ringCore46 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,8],[2,7,9],[3,8,10],[5,9,10],[4,6,11],[5,7,12],[6,7,13],[8,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,8),(5,7),(5,9),(6,8),(6,10),(7,9),(7,10),(8,11),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{3,6,8,10},6272,[0]⟩]⟩

def ringCore47 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,10],[2,7,10],[3,8,11],[5,9,12],[6,9,11],[7,8,12],[4,5,13],[6,8,13],[7,9,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,10),(5,7),(5,10),(6,8),(6,11),(7,9),(7,12),(8,9),(8,11),(9,12),(10,13),(11,13),(12,13)],
   [⟨{4,5,10,13},263424,[0]⟩]⟩

def ringCore48 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,4,6],[1,3,10],[2,7,11],[3,8,12],[5,9,11],[6,9,12],[7,8,10],[4,9,13],[5,7,13],[6,8,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,10),(5,7),(5,11),(6,8),(6,12),(7,9),(7,11),(8,9),(8,12),(9,10),(10,13),(11,13),(12,13)],
   [⟨{4,9,10,13},393472,[0]⟩]⟩

def ringCore49 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,7],[1,6,10],[2,8,10],[3,4,11],[3,9,11],[5,9,12],[7,8,12],[4,5,13],[6,7,13],[8,9,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,10),(5,8),(5,10),(6,11),(7,9),(7,11),(8,9),(8,12),(9,12),(10,13),(11,13),(12,13)],
   [⟨{4,5,10,13},264704,[0]⟩]⟩

def ringCore50 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,7],[1,6,10],[2,8,11],[3,4,10],[3,9,12],[5,9,11],[7,8,12],[4,6,13],[5,8,13],[7,9,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,10),(5,8),(5,11),(6,10),(7,9),(7,12),(8,9),(8,11),(9,12),(10,13),(11,13),(12,13)],
   [⟨{3,4,6,10,13},267072,[0,768,4096,4672,262208,266496]⟩]⟩

def ringCore51 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,7],[1,6,11],[2,8,12],[3,4,10],[3,9,10],[5,9,12],[7,8,11],[6,7,13],[4,9,13],[5,8,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,6),(4,11),(5,8),(5,12),(6,10),(7,9),(7,10),(8,9),(8,12),(9,11),(10,13),(11,13),(12,13)],
   [⟨{4,9,11,13},655872,[0]⟩]⟩

def ringCore52 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,7],[1,8,10],[2,9,11],[3,9,10],[3,8,12],[4,7,12],[5,6,11],[4,6,13],[5,9,13],[7,8,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,10),(5,9),(5,11),(6,9),(6,10),(7,8),(7,12),(8,12),(9,11),(10,13),(11,13),(12,13)],
   [⟨{4,6,10,13},270848,[0]⟩]⟩

def ringCore53 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,13],[1,7,8],[2,7,9],[3,10,13],[4,5,9],[4,10,11],[5,7,12],[6,8,12],[8,12,13],[9,10,11],[3,6,11]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,13),(4,7),(4,8),(5,7),(5,9),(6,10),(6,13),(7,9),(8,10),(8,11),(9,12),(10,12),(11,12),(11,13)],
   [⟨{4,8,10,11},98816,[0]⟩]⟩

def ringCore54 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,13],[1,7,10],[2,7,11],[3,8,9],[4,5,10],[6,11,13],[6,12,13],[4,7,12],[5,8,12],[9,10,11],[3,8,9]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,13),(4,7),(4,10),(5,7),(5,11),(6,8),(6,9),(7,10),(8,11),(8,13),(9,12),(9,13),(10,12),(11,12)],
   [⟨{5,8,11,12},1083392,[0]⟩]⟩

def ringCore55 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,7],[0,5,6],[1,6,8],[3,7,9],[3,4,10],[2,5,11],[4,9,10],[5,8,12],[6,8,13],[7,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,7),(3,5),(3,6),(4,6),(4,8),(5,7),(5,9),(6,10),(7,11),(8,9),(8,10),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{3,5,7,9},3136,[0]⟩]⟩

def ringCore56 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,9],[0,5,7],[1,6,8],[3,6,7],[4,5,10],[3,5,11],[4,9,10],[2,8,12],[6,8,13],[7,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,9),(3,5),(3,7),(4,6),(4,8),(5,6),(5,7),(6,10),(7,11),(8,9),(8,10),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{4,8,9,10},49664,[0]⟩]⟩

def ringCore57 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,9],[0,5,8],[1,6,7],[3,6,7],[4,5,10],[4,5,11],[3,9,10],[2,8,12],[6,8,13],[7,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,9),(3,5),(3,8),(4,6),(4,7),(5,6),(5,7),(6,10),(7,11),(8,9),(8,10),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{3,8,9,10},49280,[0]⟩]⟩

def ringCore58 : Core :=
  ⟨[[1,2,3],[0,2,6],[0,1,9],[0,4,8],[3,7,8],[6,7,9],[1,5,10],[4,5,10],[3,4,11],[2,5,12],[6,7,13],[8,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,2),(1,6),(2,9),(3,4),(3,8),(4,7),(4,8),(5,6),(5,7),(5,9),(6,10),(7,10),(8,11),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{5,6,7,9},7168,[0]⟩]⟩

def ringCore59 : Core :=
  ⟨[[1,2,3],[0,3,7],[0,4,7],[0,1,8],[2,5,6],[4,6,9],[4,5,10],[1,2,11],[3,9,10],[5,8,12],[6,8,13],[7,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,3),(1,7),(2,4),(2,7),(3,8),(4,5),(4,6),(5,6),(5,9),(6,10),(7,11),(8,9),(8,10),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{3,8,9,10},49280,[0]⟩]⟩

def ringCore60 : Core :=
  ⟨[[1,2,3],[0,3,7],[0,4,8],[0,1,9],[2,5,6],[4,6,7],[4,5,10],[1,5,11],[2,9,10],[3,8,12],[6,8,13],[7,12,13],[9,11,13],[10,11,12]],
   [(0,1),(0,2),(0,3),(1,3),(1,7),(2,4),(2,8),(3,9),(4,5),(4,6),(5,6),(5,7),(6,10),(7,11),(8,9),(8,10),(9,12),(10,13),(11,12),(11,13),(12,13)],
   [⟨{2,8,9,10},49216,[0]⟩]⟩

def ringCore61 : Core :=
  ⟨[[1,2,4],[0,2,5],[0,1,6],[4,7,8],[0,3,10],[1,7,11],[2,9,12],[3,5,10],[3,9,11],[6,8,12],[4,7,13],[5,8,13],[6,9,13],[10,11,12]],
   [(0,1),(0,2),(0,4),(1,2),(1,5),(2,6),(3,4),(3,7),(3,8),(4,10),(5,7),(5,11),(6,9),(6,12),(7,10),(8,9),(8,11),(9,12),(10,13),(11,13),(12,13)],
   [⟨{5,8,11,13},591872,[0]⟩]⟩

def ringCore62 : Core :=
  ⟨[[1,2,12],[0,6,12],[0,5,13],[4,5,13],[3,6,7],[2,3,8],[1,4,9],[4,10,12],[5,11,13],[6,10,11],[7,9,11],[8,9,10],[0,1,7],[2,3,8]],
   [(0,1),(0,2),(0,12),(1,6),(1,12),(2,5),(2,13),(3,4),(3,5),(3,13),(4,6),(4,7),(5,8),(6,9),(7,10),(7,12),(8,11),(8,13),(9,10),(9,11),(10,11)],
   [⟨{3,4,6,7},3200,[0]⟩]⟩

def ringCore63 : Core :=
  ⟨[[1,3,4],[0,4,12],[5,12,13],[0,6,13],[0,1,9],[2,10,13],[3,7,8],[6,8,12],[6,7,11],[4,10,11],[5,9,11],[8,9,10],[1,2,7],[2,3,5]],
   [(0,1),(0,3),(0,4),(1,4),(1,12),(2,5),(2,12),(2,13),(3,6),(3,13),(4,9),(5,10),(5,13),(6,7),(6,8),(7,8),(7,12),(8,11),(9,10),(9,11),(10,11)],
   [⟨{0,1,3,4,12},31,[0,1,11,12,18,21]⟩]⟩

def ringCore64 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,8],[1,6,9],[2,7,8],[3,4,9],[5,10,11],[3,5,12],[4,6,13],[7,11,12],[7,10,14],[8,10,15],[9,14,15],[11,13,15],[12,13,14]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,8),(4,6),(4,9),(5,7),(5,8),(6,9),(7,10),(7,11),(8,12),(9,13),(10,11),(10,12),(11,14),(12,15),(13,14),(13,15),(14,15)],
   [⟨{3,5,8,12},34944,[0]⟩]⟩

def ringCore65 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,5],[0,6,9],[1,6,10],[2,7,8],[3,4,9],[5,8,11],[5,7,12],[3,6,13],[4,11,12],[7,10,14],[8,10,15],[9,14,15],[11,13,15],[12,13,14]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,9),(4,6),(4,10),(5,7),(5,8),(6,9),(7,8),(7,11),(8,12),(9,13),(10,11),(10,12),(11,14),(12,15),(13,14),(13,15),(14,15)],
   [⟨{4,10,11,12},393728,[0]⟩]⟩

def ringCore66 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,8],[0,5,9],[1,6,10],[3,7,9],[4,7,8],[5,6,11],[2,6,13],[3,5,14],[4,11,12],[7,10,12],[10,11,15],[8,14,15],[9,13,15],[12,13,14]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,8),(3,5),(3,9),(4,6),(4,10),(5,7),(5,9),(6,7),(6,8),(7,11),(8,13),(9,14),(10,11),(10,12),(11,12),(12,15),(13,14),(13,15),(14,15)],
   [⟨{4,6,7,8},12544,[0]⟩]⟩

def ringCore67 : Core :=
  ⟨[[1,2,3],[0,2,4],[0,1,11],[0,7,9],[1,5,10],[4,6,8],[5,7,8],[3,6,9],[5,6,12],[3,7,13],[4,11,12],[2,10,14],[8,10,15],[9,14,15],[11,13,15],[12,13,14]],
   [(0,1),(0,2),(0,3),(1,2),(1,4),(2,11),(3,7),(3,9),(4,5),(4,10),(5,6),(5,8),(6,7),(6,8),(7,9),(8,12),(9,13),(10,11),(10,12),(11,14),(12,15),(13,14),(13,15),(14,15)],
   [⟨{4,10,11,12},393728,[0]⟩]⟩

def ringCores : List Core := [
  ringCore0,ringCore1,ringCore2,ringCore3,ringCore4,ringCore5,
  ringCore6,ringCore7,ringCore8,ringCore9,ringCore10,ringCore11,
  ringCore12,ringCore13,ringCore14,ringCore15,ringCore16,ringCore17,
  ringCore18,ringCore19,ringCore20,ringCore21,ringCore22,ringCore23,
  ringCore24,ringCore25,ringCore26,ringCore27,ringCore28,ringCore29,
  ringCore30,ringCore31,ringCore32,ringCore33,ringCore34,ringCore35,
  ringCore36,ringCore37,ringCore38,ringCore39,ringCore40,ringCore41,
  ringCore42,ringCore43,ringCore44,ringCore45,ringCore46,ringCore47,
  ringCore48,ringCore49,ringCore50,ringCore51,ringCore52,ringCore53,
  ringCore54,ringCore55,ringCore56,ringCore57,ringCore58,ringCore59,
  ringCore60,ringCore61,ringCore62,ringCore63,ringCore64,ringCore65,
  ringCore66,ringCore67]

end Chroma.OS
end

/- OSLaw -/
section
namespace Chroma.OS

def mass (k mask m : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range k).filter (fun i => mask.testBit i), (1 + (m.testBit i).toNat)

structure Law where
  mask : ℕ
  off : List ℕ
  blank : ℕ
  rings : List ℕ

def Law.Holds (k m : ℕ) (r : Law) : Prop :=
  m &&& r.mask ∈ r.off ∨ (m &&& r.blank = 0 ∧ ∀ C ∈ r.rings, Odd (mass k C m))

def Possible (g : Core) (rs : List Law) (m : ℕ) : Prop :=
  m < 2^g.edges.length ∧ (∃ s ∈ g.sources, m &&& s.mask ∉ s.off) ∧
    ∀ r ∈ rs, Law.Holds g.edges.length m r

def armLength (m t i : ℕ) : ℕ :=
  (m.testBit i).toNat + 2 * (t.testBit i).toNat

end Chroma.OS
end

/- OSCheck -/
section
namespace Chroma.OS
open Finset

abbrev Trace := List (ℕ × ℕ)

def roll (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

def Trace.atV (z : Trace) (i : ℕ) : ℕ := (z[i]?.getD (0, 0)).1

def Trace.atE (z : Trace) (i : ℕ) : ℕ := (z[i]?.getD (0, 0)).2

def testStep (g : Core) (d : Finset ℕ) (t : ℕ) (z : Trace) (i : ℕ) : Bool :=
  let x := z.atV i
  let y := z.atV (roll z.length i)
  let j := z.atE i
  let e := g.edges[j]?.getD (0, 0)
  decide (x < g.table.length ∧ x ∉ d ∧ j < g.edges.length ∧ t.testBit j = false ∧
    (e = (x, y) ∨ e = (y, x)))

def testTrace (g : Core) (d : Finset ℕ) (t C : ℕ) (z : Trace) : Bool :=
  decide (3 ≤ z.length ∧ (z.map Prod.fst).Nodup ∧ (z.map Prod.snd).Nodup ∧
    (z.map Prod.snd).toFinset = (range g.edges.length).filter fun i => C.testBit i) &&
    (List.range z.length).all (testStep g d t z)

def testTraces (g : Core) (d : Finset ℕ) (t : ℕ) : List ℕ → List Trace → Bool
  | [], [] => true
  | C :: xs, z :: zs => testTrace g d t C z && testTraces g d t xs zs
  | _, _ => false

def testLeaf (g : Core) (d : Finset ℕ) (x : ℕ) : Bool :=
  decide (x < g.table.length ∧ x ∉ d ∧ (typed g.table x \ d).card ≤ 1)

def testBlank (g : Core) (d : Finset ℕ) (t blank i : ℕ) : Bool :=
  let e := g.edges[i]?.getD (0, 0)
  !(blank.testBit i) || t.testBit i || testLeaf g d e.1 || testLeaf g d e.2

def unpack (c : ℕ) : Trace :=
  (List.range (c % 16)).map fun i =>
    let b := c >>> (4 + 9*i)
    (b % 16, (b >>> 4) % 32)

def testLaws (g : Core) (d : Finset ℕ) (r : Law) (t : ℕ) (cs : List ℕ) : Bool :=
  decide (d ⊆ range g.table.length ∧ r.blank < 2^g.edges.length) &&
    (List.range g.edges.length).all (testBlank g d t r.blank) &&
    testTraces g d t r.rings (cs.map unpack)

end Chroma.OS
end

/- OSColorPlane -/
section
/-! The low and high bits of a colour are stored in two planes. The
j-th bit in each plane belongs to the j-th marking of the same graph. -/
namespace Chroma.OS.Ink

abbrev Plane := ℕ × ℕ

def tint (l h : Bool) : Hue :=
  ⟨l.toNat + 2 * h.toNat,by cases l <;> cases h <;> decide⟩

def read (j : ℕ) (p : Plane) := tint (p.1.testBit j) (p.2.testBit j)

def apart (p q : Plane) := (p.1 ^^^ q.1) ||| (p.2 ^^^ q.2)
def same (s : ℕ) (p q : Plane) := s ^^^ apart p q

def mix (s : ℕ) (a b c : Plane) :=
  (same s a b &&& apart a c) ||| (apart a b &&& (same s c a ||| same s c b))

def fit (s u : ℕ) (v : Bool) (a b c d : Plane) :=
  let t := (s,s)
  let finite := apart b t &&& apart d t
  apart a b &&& apart c d &&& (bif v then
    (s ^^^ u) &&& finite &&& apart b d &&& (same s a d ||| same s a t) &&&
      (same s c b ||| same s c t)
  else
    ((s ^^^ u) &&& same s a d &&& same s b c) |||
    (u &&& finite &&& same s b d &&& mix s t a c))

private theorem tint_test : ∀ x y z w : Bool,
    ((x ^^ z) || (y ^^ w)) = true ↔ tint x y ≠ tint z w := by decide

theorem apart_bit (j : ℕ) (p q : Plane) :
    (apart p q).testBit j = true ↔ read j p ≠ read j q := by
  rw [apart,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,tint_test]
  rfl

variable {s j : ℕ}

theorem same_bit (hs : s.testBit j = true) (p q : Plane) :
    (same s p q).testBit j = true ↔ read j p = read j q := by
  rw [same,Nat.testBit_xor,hs,Bool.xor_iff_ne,ne_eq,eq_comm (a := true),apart_bit]
  exact not_not

private theorem mix_test (a b c : Hue) :
    (a = b ∧ a ≠ c ∨ a ≠ b ∧ (c = a ∨ c = b)) ↔
      ({a,b,c} : Finset Hue).card = 2 := by
  rw [← mixB_iff,mixB]
  by_cases h : a = b
  · subst b
    simp [Fin.val_inj]
  have hn : a.val ≠ b.val := fun e => h (Fin.ext e)
  simp [h,hn,Fin.val_inj]

theorem mix_bit (hs : s.testBit j = true) (a b c : Plane) :
    (mix s a b c).testBit j = true ↔
      ({read j a,read j b,read j c} : Finset Hue).card = 2 := by
  simp only [mix,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    same_bit hs,apart_bit,mix_test]

theorem fit_bit (hs : s.testBit j = true) (u : ℕ) (v : Bool) (a b c d : Plane)
    (h : (fit s u v a b c d).testBit j = true) :
    ArmFit ((u.testBit j).toNat + 2 * v.toNat) (read j a) (read j b) (read j c) (read j d) := by
  have ht : read j (s,s) = topHue := by rw [read,hs]; rfl
  cases v <;> cases e : u.testBit j <;>
    simp only [fit,Bool.cond_false,Bool.cond_true,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,same_bit hs,apart_bit,mix_bit hs,ht,Nat.testBit_xor,hs,e,
      Bool.true_xor,Bool.not_true,Bool.not_false,Bool.false_eq_true,false_and,true_and,
      or_false,false_or,and_assoc] at h
  · exact ⟨h.1,h.2.1,h.2.2⟩
  · exact armFit_one.mpr h
  · exact (armFit_even (by decide) (by decide)).mpr h
  · exact h.2.2.elim

end Chroma.OS.Ink
end

/- OSPlane -/
section
/-! Evaluate one predicate simultaneously on every free edge assignment.
Position w of the i-th plane stores bit i of w. -/
namespace Chroma.OS.Test

def fill (n : ℕ) : ℕ := (1 <<< 2^n) - 1

theorem fill_bit (n w : ℕ) : (fill n).testBit w = decide (w < 2^n) := by
  rw [fill, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def plane (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    bif i == n then fill n <<< 2^n
    else let z := plane i n
         z ||| z <<< 2^n

theorem plane_bit (i n w : ℕ) :
    (plane i n).testBit w = (decide (w < 2^n) && w.testBit i) := by
  induction n generalizing w with
  | zero =>
    rw [plane, Nat.zero_testBit, pow_zero]
    by_cases hw : w < 1
    · rw [show w = 0 by omega, Nat.zero_testBit, Bool.and_false]
    · simp only [decide_eq_false hw, Bool.false_and]
  | succ n ih =>
    rw [plane, pow_succ]
    by_cases h : i = n
    · subst i
      rw [beq_self_eq_true, Bool.cond_true, Nat.testBit_shiftLeft, fill_bit]
      by_cases hw : 2^n ≤ w
      · have hl : w - 2^n < 2^n ↔ w < 2^n * 2 := by omega
        rw [decide_eq_true hw, Bool.true_and]
        simp only [← hl]
        by_cases hw' : w - 2^n < 2^n
        · have he := Nat.testBit_two_pow_add_eq (w-2^n) n
          rw [Nat.add_sub_of_le hw, Nat.testBit_lt_two_pow hw'] at he
          rw [he, Bool.not_false, Bool.and_true]
        · rw [decide_eq_false hw', Bool.false_and]
      · rw [decide_eq_false hw, Bool.false_and, Nat.testBit_lt_two_pow (by omega),
          Bool.and_false]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.cond_false, Nat.testBit_or,
        Nat.testBit_shiftLeft, ih]
      by_cases hw : 2^n ≤ w
      · have hl : w - 2^n < 2^n ↔ w < 2^n * 2 := by omega
        rw [decide_eq_false (not_lt.mpr hw), Bool.false_and, Bool.false_or,
          decide_eq_true hw, Bool.true_and]
        simp only [hl]
        by_cases hu : w < 2^n * 2
        · rcases lt_or_gt_of_ne h with hi | hi
          · have he := Nat.testBit_two_pow_add_gt hi (w - 2^n)
            rw [Nat.add_sub_of_le hw] at he
            rw [he]
          · have hle : 2^n * 2 ≤ 2^i := by
              rw [← pow_succ]
              exact Nat.pow_le_pow_right (by decide) hi
            rw [Nat.testBit_lt_two_pow (show w < 2^i by omega),
              Nat.testBit_lt_two_pow (show w - 2^n < 2^i by omega)]
        · rw [decide_eq_false hu, Bool.false_and, Bool.false_and]
      · rw [decide_eq_false hw, Bool.false_and, Bool.or_false, decide_eq_true (by omega),
          decide_eq_true (by omega)]

def gather {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| gather f xs

theorem gather_iff {α : Type} (f : α → ℕ) (xs : List α) (w : ℕ) :
    (gather f xs).testBit w = true ↔ ∃ x ∈ xs, (f x).testBit w = true := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

def common {α : Type} (n : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => fill n
  | x :: xs => f x &&& common n f xs

theorem common_iff {n w : ℕ} (hw : w < 2^n) {α : Type} (f : α → ℕ) (xs : List α) :
    (common n f xs).testBit w = true ↔ ∀ x ∈ xs, (f x).testBit w = true := by
  induction xs with
  | nil => simp [common, fill_bit, hw]
  | cons x xs ih => simp [common, Nat.testBit_and, ih]

theorem neg_iff {n w : ℕ} (hw : w < 2^n) (x : ℕ) :
    (fill n ^^^ x).testBit w = true ↔ ¬ x.testBit w = true := by
  rw [Nat.testBit_xor, fill_bit, decide_eq_true hw]
  cases x.testBit w <;> decide

end Chroma.OS.Test
end
