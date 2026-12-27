import Mathlib

theorem Conjectures.MolsTen.GradientCentralizationSumIdentity : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n → ∑ i, (x i - (∑ j, x j) / n) = 0 ∧ ∑ i, ((∑ j, x j) / n - x i) = 0 ∧ ∀ c : ℝ, ∑ i, (x i - c) = (∑ i, x i) - n * c := by
  intro n x hn
  have hthird : ∀ c : ℝ, ∑ i, (x i - c) = (∑ i, x i) - n * c := by
    intro c
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  refine ⟨?_, ?_, hthird⟩
  · rw [hthird]
    field_simp
    ring
  · rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
