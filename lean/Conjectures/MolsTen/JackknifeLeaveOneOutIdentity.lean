import Mathlib

theorem Conjectures.MolsTen.JackknifeLeaveOneOutIdentity : ∀ (n : ℕ) (x : Fin n → ℝ), ∑ i, ((∑ j, x j) - x i) = ((n : ℝ) - 1) * ∑ j, x j ∧ ∑ i, x i + ∑ i, ((∑ j, x j) - x i) = (n : ℝ) * ∑ j, x j := by
  intro n x
  have h1 : ∑ i, ((∑ j, x j) - x i) = ((n : ℝ) - 1) * ∑ j, x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨h1, by linarith [h1]⟩
