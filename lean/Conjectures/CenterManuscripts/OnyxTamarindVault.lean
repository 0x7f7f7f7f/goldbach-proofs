import Mathlib

theorem Conjectures.CenterManuscripts.OnyxTamarindVault : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x : ℚ), a.1 = 0 → a.2.1 = 0 → a.2.2.1 = 0 → ((W a).toAffine.Equation x 0 ∧ 3 * x ^ 2 + a.2.2.2.1 = 0 ↔ a.2.2.2.1 = - 3 * x ^ 2 ∧ a.2.2.2.2 = 2 * x ^ 3 ∧ 4 * a.2.2.2.1 ^ 3 + 27 * a.2.2.2.2 ^ 2 = 0 ∧ (W a).Δ = 0)) := by
  intro W a x h1 h2 h3
  constructor
  · rintro ⟨h, hd⟩
    rw [WeierstrassCurve.Affine.equation_iff] at h
    have h' : (0 : ℚ) ^ 2 + a.1 * x * 0 + a.2.2.1 * 0 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h
    have ha4 : a.2.2.2.1 = - 3 * x ^ 2 := by
      linear_combination hd
    have ha6 : a.2.2.2.2 = 2 * x ^ 3 := by
      rw [h1, h2, h3] at h'
      linear_combination - h' - x * hd
    refine ⟨ha4, ha6, ?_, ?_⟩
    · rw [ha4, ha6]
      ring
    · show - (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) = 0
      rw [h1, h2, h3, ha4, ha6]
      ring
  · rintro ⟨ha4, ha6, -, -⟩
    constructor
    · rw [WeierstrassCurve.Affine.equation_iff]
      have h'' : (0 : ℚ) ^ 2 + a.1 * x * 0 + a.2.2.1 * 0 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := by
        rw [h1, h2, h3, ha4, ha6]
        ring
      exact h''
    · rw [ha4]
      ring
