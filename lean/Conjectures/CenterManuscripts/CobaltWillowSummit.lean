import Mathlib

theorem Conjectures.CenterManuscripts.CobaltWillowSummit : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ), a.1 = 0 → a.2.2.1 = 0 → a.2.2.2.2 = 0 → (W a).toAffine.Equation x y → x ≠ 0 → (W (0, - 2 * a.2.1, 0, a.2.1 ^ 2 - 4 * a.2.2.2.1, 0)).toAffine.Equation (y ^ 2 / x ^ 2) (y * (a.2.2.2.1 - x ^ 2) / x ^ 2) ∧ y ^ 2 / x ^ 2 = x + a.2.1 + a.2.2.2.1 / x ∧ (y ^ 2 / x ^ 2) * x = x ^ 2 + a.2.1 * x + a.2.2.2.1) := by
  intro W a x y h1 h3 h6 h hx
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' : y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h
  have he : y ^ 2 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x := by
    rw [h1, h3, h6] at h'
    linear_combination h'
  have hX : y ^ 2 / x ^ 2 = x + a.2.1 + a.2.2.2.1 / x := by
    rw [he]
    field_simp [hx] <;> ring
  have hY : (y * (a.2.2.2.1 - x ^ 2) / x ^ 2) ^ 2 = (y ^ 2 / x ^ 2) * ((a.2.2.2.1 - x ^ 2) ^ 2 / x ^ 2) := by
    field_simp [hx] <;> ring
  refine ⟨?_, hX, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (y * (a.2.2.2.1 - x ^ 2) / x ^ 2) ^ 2 + 0 * (y ^ 2 / x ^ 2) * (y * (a.2.2.2.1 - x ^ 2) / x ^ 2) + 0 * (y * (a.2.2.2.1 - x ^ 2) / x ^ 2) = (y ^ 2 / x ^ 2) ^ 3 + (- 2 * a.2.1) * (y ^ 2 / x ^ 2) ^ 2 + (a.2.1 ^ 2 - 4 * a.2.2.2.1) * (y ^ 2 / x ^ 2) + 0
    rw [hY, hX]
    field_simp [hx] <;> ring
  · rw [hX]
    field_simp [hx] <;> ring
