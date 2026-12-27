import Mathlib

theorem Conjectures.MolsTen.DropoutInvertedScalingIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (p : ℝ), 0 < p → p ≤ 1 → ∑ i, p * (x i / p) = ∑ i, x i ∧ ∑ i, p * (x i / p) ^ 2 = (∑ i, x i ^ 2) / p ∧ ∑ i, x i ^ 2 ≤ ∑ i, p * (x i / p) ^ 2 ∧ ∑ i, (p * (x i / p - x i) ^ 2 + (1 - p) * (0 - x i) ^ 2) = ((1 - p) / p) * ∑ i, x i ^ 2 := by
  intro n x p hp hp1
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hsq : ∑ i, p * (x i / p) ^ 2 = (∑ i, x i ^ 2) / p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  refine ⟨Finset.sum_congr rfl fun i _ => by field_simp, hsq, ?_, ?_⟩
  · rw [hsq, le_div_iff₀ hp]
    have hnonneg : 0 ≤ ∑ i, x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp1 hnonneg]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
