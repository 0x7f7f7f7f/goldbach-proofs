import Mathlib

theorem Conjectures.MolsTen.PrivateSetIntersectionCardinalityBound : (∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1) → ∑ i, a i * b i ≤ ∑ i, a i ∧ ∑ i, a i * b i ≤ ∑ i, b i ∧ ∑ i, (a i * b i + (1 - a i) * (1 - b i)) = n - ∑ i, a i - ∑ i, b i + 2 * ∑ i, a i * b i ∧ 0 ≤ ∑ i, a i * b i) := by
  intro n a b ha Ha hb Hb
  refine ⟨Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (ha i) (Hb i)),
    Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (hb i) (Ha i)), ?_,
    Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (hb i))⟩
  have he (i : Fin n) : a i * b i + (1 - a i) * (1 - b i) = 1 - a i - b i + 2 * (a i * b i) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp