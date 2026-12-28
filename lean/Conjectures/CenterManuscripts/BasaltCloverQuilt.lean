import Mathlib

theorem Conjectures.CenterManuscripts.BasaltCloverQuilt : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ), (W a).toAffine.Equation x y → 2 * y + a.1 * x + a.2.2.1 = 0 → (4 * x ^ 3 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 2 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x + (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) = 0 ∧ 4 * (W a).Δ = (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 2 * ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ∧ ((W a).Δ = 0 ↔ 6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1) = 0 ∨ (a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) = 0))) := by
  intro W a x y h ht
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' : y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h
  have hf : 4 * x ^ 3 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 2 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x + (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) = 0 := by
    linear_combination - 4 * h' + (2 * y + a.1 * x + a.2.2.1) * ht
  have hfac : 4 * (W a).Δ = (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 2 * ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1)) := by
    show 4 * (- (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)) = (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 2 * ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1))
    linear_combination (- (a.1 ^ 2 + 4 * a.2.1) ^ 3 + 36 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) + 108 * (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 216 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x - 108 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) + 432 * x ^ 3) * hf
  have hiff : (W a).Δ = 0 ↔ 6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1) = 0 ∨ (a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) = 0 := by
    constructor
    · intro hD
      have hprod : (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 2 * ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1)) = 0 := by
        linear_combination - hfac + 4 * hD
      rcases mul_eq_zero.mp hprod with hsq | hq
      · left
        have hpp : (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) * (6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hpp with hp | hp
        · exact hp
        · exact hp
      · right
        exact hq
    · rintro (hp | hq)
      · have hfour : 4 * (W a).Δ = 0 := by
          linear_combination hfac + ((6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) * ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 8 * (a.1 ^ 2 + 4 * a.2.1) * x - 48 * x ^ 2 - 32 * (2 * a.2.2.2.1 + a.1 * a.2.2.1))) * hp
        linear_combination hfour / 4
      · have hfour : 4 * (W a).Δ = 0 := by
          linear_combination hfac + ((6 * x ^ 2 + (a.1 ^ 2 + 4 * a.2.1) * x + (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 2) * hq
        linear_combination hfour / 4
  exact ⟨hf, hfac, hiff⟩
