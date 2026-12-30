import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion

namespace GV.Grid

open Finset

/-- Averaging the order ranks of the voters controls the total variation
of their weighted error rate. -/
theorem avg {P J : Type} [LinearOrder P] (S : Finset P) (D : J → P → Bool) (n : ℕ)
    (F : Finset J) (w : J → ℝ) (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) = 1)
    (hh : ∀ x ∈ F, ¬ GV.Pairs.Many S (D x) n) :
    ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ ((2*n : ℕ) : ℝ)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j →
        r i + |(∑ x ∈ F, if D x i = true then 0 else w x) -
          (∑ x ∈ F, if D x j = true then 0 else w x)| ≤ r j := by
  classical
  choose! r hbound hstep using fun x hx => GV.Pairs.rank (hh x hx)
  refine ⟨fun i => ∑ x ∈ F, w x * r x i, ?_, ?_⟩
  · intro i hi
    refine ⟨sum_nonneg fun x hx => mul_nonneg (hw x hx) (hbound x hx i hi).1, ?_⟩
    calc
      _ ≤ ∑ x ∈ F, w x * ((2*n : ℕ) : ℝ) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hbound x hx i hi).2 (hw x hx)
      _ = _ := by rw [← sum_mul, ht, one_mul]
  · intro i hi j hj hij
    rw [← sum_sub_distrib]
    apply (add_le_add_right (abs_sum_le_sum_abs _ _) _).trans
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_left (hstep x hx i hi j hj hij) (hw x hx)
    rw [mul_add] at h
    cases hi' : D x i <;> cases hj' : D x j <;>
      simpa [hi', hj', abs_of_nonneg (hw x hx)] using h

end GV.Grid
