import Mathlib

theorem Conjectures.MolsTen.PolyakStepSizeDescentBound : ∀ (f fs Δ G η L : ℝ), Δ = f - fs → 0 ≤ Δ → 0 < G → η * G = Δ → 0 ≤ L → L * η ≤ 1 → f - η * G + (L / 2) * η ^ 2 * G ≤ fs + Δ / 2 ∧ 0 ≤ η := by
  intro f fs Δ G η L hΔ hΔ0 hG hη hL hLη
  have hη0 : 0 ≤ η := by
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hG
    linarith
  have hterm : (L / 2) * η ^ 2 * G = (L * η) * Δ / 2 := by
    linear_combination (L * η / 2) * hη
  have hle : (L * η) * Δ / 2 ≤ Δ / 2 := by
    have h := mul_le_mul_of_nonneg_right hLη hΔ0
    linarith
  refine ⟨by linarith, hη0⟩
