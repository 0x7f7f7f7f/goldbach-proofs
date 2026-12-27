import Mathlib

theorem Conjectures.MolsTen.GaussianMechanismPrivacyCertificate : ∀ (n : ℕ) (d : Fin n → ℝ) (Δ σ x a b : ℝ), 0 ≤ Δ → 0 < σ → (∀ i, |d i| ≤ Δ) → ((x - b) ^ 2 - (x - a) ^ 2) / (2 * σ ^ 2) = (a - b) * (2 * x - a - b) / (2 * σ ^ 2) ∧ ∑ i, d i ^ 2 ≤ (n : ℝ) * Δ ^ 2 ∧ 0 ≤ ∑ i, d i ^ 2 := by
  intro n d Δ σ x a b hΔ hσ hd
  have hbound : ∑ i, d i ^ 2 ≤ (n : ℝ) * Δ ^ 2 := by
    calc ∑ i, d i ^ 2 ≤ ∑ _i : Fin n, Δ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := abs_le.mp (hd i)
          have hprod : 0 ≤ (Δ - d i) * (Δ + d i) :=
            mul_nonneg (by linarith [hi.2]) (by linarith [hi.1])
          nlinarith [hprod]
      _ = (n : ℝ) * Δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  refine ⟨by ring, hbound,
    Finset.sum_nonneg fun i _ => sq_nonneg _⟩
