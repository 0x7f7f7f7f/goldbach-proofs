import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/- Quadratic gates and a sum of squares as in Bhargava and Burungale,
arXiv 2611.16130v2, section 6. Additions stay linear, so only products
require a fresh wire. -/

namespace HqqFixedReduction

open MvPolynomial

noncomputable section

variable {ι A B : Type} {p q : MvPolynomial ι ℤ}

/-- Vanishing of the nonnegative cost forces the linear output to have the
right value. Conversely, every input admits a zero-cost wiring. -/
structure Circuit (p : MvPolynomial ι ℤ) (A : Type) where
  cost : MvPolynomial (ι ⊕ A) ℤ
  value : MvPolynomial (ι ⊕ A) ℤ
  cost_degree : cost.totalDegree ≤ 4
  value_degree : value.totalDegree ≤ 1
  nonneg : ∀ (x : ι → ℚ) (w : A → ℚ), 0 ≤ aeval (Sum.elim x w) cost
  sound : ∀ (x : ι → ℚ) (w : A → ℚ), aeval (Sum.elim x w) cost = 0 →
    aeval (Sum.elim x w) value = aeval x p
  complete : ∀ x : ι → ℚ, ∃ w : A → ℚ, aeval (Sum.elim x w) cost = 0

theorem eval_wire (x : ι → ℚ) (w : B → ℚ) (f : A → B)
    (P : MvPolynomial (ι ⊕ A) ℤ) :
    aeval (Sum.elim x w) (rename (Sum.map id f) P) =
      aeval (Sum.elim x (w ∘ f)) P := by
  rw [aeval_rename]
  congr 2
  funext i
  cases i <;> rfl

def constant (c : ℤ) : Circuit (C c : MvPolynomial ι ℤ) Empty where
  cost := 0
  value := C c
  cost_degree := by simp
  value_degree := by rw [totalDegree_C]; exact Nat.zero_le _
  nonneg := by simp
  sound := by simp
  complete x := ⟨Empty.elim, map_zero _⟩

def add (l : Circuit p A) (r : Circuit q B) : Circuit (p + q) (A ⊕ B) where
  cost := rename (Sum.map id Sum.inl) l.cost + rename (Sum.map id Sum.inr) r.cost
  value := rename (Sum.map id Sum.inl) l.value + rename (Sum.map id Sum.inr) r.value
  cost_degree := (totalDegree_add _ _).trans (max_le
    ((totalDegree_rename_le _ _).trans l.cost_degree)
    ((totalDegree_rename_le _ _).trans r.cost_degree))
  value_degree := (totalDegree_add _ _).trans (max_le
    ((totalDegree_rename_le _ _).trans l.value_degree)
    ((totalDegree_rename_le _ _).trans r.value_degree))
  nonneg x w := by
    rw [map_add, eval_wire, eval_wire]
    exact add_nonneg (l.nonneg _ _) (r.nonneg _ _)
  sound x w h := by
    rw [map_add, eval_wire, eval_wire, add_eq_zero_iff_of_nonneg
      (l.nonneg _ _) (r.nonneg _ _)] at h
    rw [map_add, eval_wire, eval_wire, l.sound _ _ h.1, r.sound _ _ h.2, map_add]
  complete x := by
    obtain ⟨u, hu⟩ := l.complete x
    obtain ⟨v, hv⟩ := r.complete x
    refine ⟨Sum.elim u v, ?_⟩
    rw [map_add, eval_wire, eval_wire]
    exact (congrArg₂ (· + ·) hu hv).trans (add_zero _)

/-- The new variable at none records the product. The old wires are at some. -/
def timesVar (c : Circuit p A) (i : ι) : Circuit (p * X i) (Option A) where
  cost := rename (Sum.map id some) c.cost +
    (X (Sum.inr none) - rename (Sum.map id some) c.value * X (Sum.inl i)) ^ 2
  value := X (Sum.inr none)
  cost_degree := by
    refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_rename_le _ _).trans c.cost_degree) ?_)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_rename_le _ _).trans c.value_degree) (totalDegree_X _).le)
  value_degree := by simp
  nonneg x w := by
    rw [map_add, eval_wire, map_pow]
    exact add_nonneg (c.nonneg _ _) (sq_nonneg _)
  sound x w h := by
    rw [map_add, eval_wire, map_pow, add_eq_zero_iff_of_nonneg
      (c.nonneg _ _) (sq_nonneg _), sq_eq_zero_iff, map_sub, sub_eq_zero, map_mul,
      eval_wire] at h
    rw [h.2, c.sound _ _ h.1, map_mul, aeval_X, aeval_X]
    rfl
  complete x := by
    obtain ⟨u, hu⟩ := c.complete x
    let w := fun j : Option A => j.elim (aeval x p * x i) u
    refine ⟨w, ?_⟩
    rw [map_add, eval_wire, map_pow, map_sub, map_mul, eval_wire,
      show w ∘ some = u from rfl, hu, c.sound x u hu, aeval_X, aeval_X]
    simp [w]

theorem compile (p : MvPolynomial ι ℤ) :
    ∃ A : Type, Finite A ∧ Nonempty (Circuit p A) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Empty, inferInstance, ⟨constant c⟩⟩
  | add p q hp hq =>
    obtain ⟨A, hA, ⟨l⟩⟩ := hp
    obtain ⟨B, hB, ⟨r⟩⟩ := hq
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite B
    exact ⟨A ⊕ B, inferInstance, ⟨add l r⟩⟩
  | mul_X p i hp =>
    obtain ⟨A, hA, ⟨c⟩⟩ := hp
    exact ⟨Option A, inferInstance, ⟨timesVar c i⟩⟩

/-- Any polynomial zero test over the rationals is a projection of a quartic. -/
theorem reduce (p : MvPolynomial ι ℤ) :
    ∃ A : Type, Finite A ∧ ∃ F : MvPolynomial (ι ⊕ A) ℤ, F.totalDegree ≤ 4 ∧
      ∀ x : ι → ℚ, (∃ w : A → ℚ, aeval (Sum.elim x w) F = 0) ↔ aeval x p = 0 := by
  obtain ⟨A, hA, ⟨c⟩⟩ := compile p
  refine ⟨A, hA, c.cost + c.value ^ 2, (totalDegree_add _ _).trans
    (max_le c.cost_degree ((totalDegree_pow _ _).trans ?_)), fun x => ?_⟩
  · have := c.value_degree
    omega
  constructor
  · rintro ⟨w, hw⟩
    rw [map_add, map_pow, add_eq_zero_iff_of_nonneg (c.nonneg _ _) (sq_nonneg _),
      sq_eq_zero_iff] at hw
    exact (c.sound _ _ hw.1).symm.trans hw.2
  · intro hx
    obtain ⟨w, hw⟩ := c.complete x
    exact ⟨w, by rw [map_add, map_pow, hw, c.sound _ _ hw, hx]; simp⟩

end

end HqqFixedReduction
