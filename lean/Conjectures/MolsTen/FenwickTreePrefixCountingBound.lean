import Mathlib

theorem Conjectures.MolsTen.FenwickTreePrefixCountingBound : ∀ (m k : ℕ) (e : Fin k → ℕ), Function.Injective e → (∀ j, e j < m) → ∑ j, (2 : ℝ) ^ (e j) ≤ 2 ^ m - 1 ∧ (∀ j, (2 : ℝ) ^ (e j) ≤ 2 ^ m) ∧ ∑ j, (2 : ℝ) ^ (e j) ≤ ∑ i ∈ Finset.range m, (2 : ℝ) ^ i := by
  intro m k e he helt
  have hgeom : ∑ i ∈ Finset.range m, (2 : ℝ) ^ i = 2 ^ m - 1 := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  have himage : ∑ j, (2 : ℝ) ^ (e j)
      = ∑ i ∈ Finset.image e Finset.univ, (2 : ℝ) ^ i := by
    exact (Finset.sum_image (fun x _ y _ h => he h)).symm
  have hsub : Finset.image e Finset.univ ⊆ Finset.range m := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    exact Finset.mem_range.mpr (helt j)
  have hle : ∑ i ∈ Finset.image e Finset.univ, (2 : ℝ) ^ i
      ≤ ∑ i ∈ Finset.range m, (2 : ℝ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)
  refine ⟨by rw [himage, ← hgeom]; exact hle, fun j => ?_, by rw [himage]; exact hle⟩
  exact pow_le_pow_right₀ (by norm_num) (le_of_lt (helt j))
