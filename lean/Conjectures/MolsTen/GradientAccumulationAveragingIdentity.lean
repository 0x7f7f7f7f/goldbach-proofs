import Mathlib

theorem Conjectures.MolsTen.GradientAccumulationAveragingIdentity : ∀ (n : ℕ) (g : Fin n → ℝ) (c : ℝ), 0 < n → (∑ i, g i) / n = ∑ i, g i / n ∧ ((∀ i, g i = c) → (∑ i, g i) / n = c) ∧ (∑ i, g i) / n * n = ∑ i, g i := by
  intro n g c hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Finset.sum_div _ _ _, fun hg => ?_, div_mul_cancel₀ _ (ne_of_gt hnR)⟩
  rw [Finset.sum_congr rfl (fun i _ => hg i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (ne_of_gt hnR)
