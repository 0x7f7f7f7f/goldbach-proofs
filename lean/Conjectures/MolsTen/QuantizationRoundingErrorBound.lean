import Mathlib

theorem Conjectures.MolsTen.QuantizationRoundingErrorBound : ∀ (x Δ : ℝ), 0 < Δ → (⌊x / Δ⌋ : ℝ) ≤ x / Δ ∧ x / Δ < ⌊x / Δ⌋ + 1 ∧ 0 ≤ x - Δ * ⌊x / Δ⌋ ∧ x - Δ * ⌊x / Δ⌋ < Δ ∧ |x - Δ * (⌊x / Δ⌋ + 1 / 2)| ≤ Δ / 2 := by
  intro x Δ hΔ
  have h1 : (⌊x / Δ⌋ : ℝ) ≤ x / Δ := Int.floor_le _
  have h2 : x / Δ < ⌊x / Δ⌋ + 1 := Int.lt_floor_add_one _
  have h3 : 0 ≤ x - Δ * ⌊x / Δ⌋ := by
    have h := mul_le_mul_of_nonneg_left h1 hΔ.le
    rw [mul_div_cancel₀ x (ne_of_gt hΔ)] at h
    linarith
  have h4 : x - Δ * ⌊x / Δ⌋ < Δ := by
    have h := mul_lt_mul_of_pos_left h2 hΔ
    rw [mul_div_cancel₀ x (ne_of_gt hΔ)] at h
    linarith [h]
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [abs_le]
  constructor <;> linarith
