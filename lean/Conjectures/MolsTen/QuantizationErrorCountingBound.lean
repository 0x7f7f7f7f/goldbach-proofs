import Mathlib

theorem Conjectures.MolsTen.QuantizationErrorCountingBound : ∀ (n : ℕ) (e : Fin n → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ i, |e i| ≤ Δ / 2) → ∑ i, (e i) ^ 2 ≤ (n : ℝ) * (Δ / 2) ^ 2 ∧ |∑ i, e i| ≤ (n : ℝ) * (Δ / 2) ∧ ∑ i, |e i| ≤ (n : ℝ) * (Δ / 2) := by
  intro n e Δ hΔ he
  have hsq : ∑ i, (e i) ^ 2 ≤ (n : ℝ) * (Δ / 2) ^ 2 := by
    calc ∑ i, (e i) ^ 2 ≤ ∑ _i : Fin n, (Δ / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h := abs_le.mp (he i)
            nlinarith [(mul_nonneg (sub_nonneg.mpr h.2)
              (show (0 : ℝ) ≤ Δ / 2 + e i by linarith [h.1]))]
      _ = (n : ℝ) * (Δ / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have habs : ∑ i, |e i| ≤ (n : ℝ) * (Δ / 2) := by
    calc ∑ i, |e i| ≤ ∑ _i : Fin n, Δ / 2 :=
          Finset.sum_le_sum fun i _ => he i
      _ = (n : ℝ) * (Δ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  refine ⟨hsq, le_trans (Finset.abs_sum_le_sum_abs e Finset.univ) habs,
    habs⟩
