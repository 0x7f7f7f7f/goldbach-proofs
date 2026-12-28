import Mathlib

theorem Conjectures.CenterManuscripts.FlintRowanCove : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ), a.1 = 0 → a.2.2.1 = 0 → a.2.2.2.2 = 0 → (W a).toAffine.Equation x y → x ≠ 0 → a.2.2.2.1 ≠ 0 → (W a).toAffine.Equation (a.2.2.2.1 / x) (- a.2.2.2.1 * y / x ^ 2) ∧ x * (a.2.2.2.1 / x) = a.2.2.2.1 ∧ a.2.2.2.1 / (a.2.2.2.1 / x) = x ∧ - a.2.2.2.1 * (- a.2.2.2.1 * y / x ^ 2) / (a.2.2.2.1 / x) ^ 2 = y) := by
  intro W a x y h1 h3 h6 h hx ha4
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' : y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h
  have he : y ^ 2 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x := by
    rw [h1, h3, h6] at h'
    linear_combination h'
  have hY : (- a.2.2.2.1 * y / x ^ 2) ^ 2 = a.2.2.2.1 ^ 2 * y ^ 2 / x ^ 4 := by
    field_simp [hx] <;> ring
  have hkey : (- a.2.2.2.1 * y / x ^ 2) ^ 2 = (a.2.2.2.1 / x) ^ 3 + a.2.1 * (a.2.2.2.1 / x) ^ 2 + a.2.2.2.1 * (a.2.2.2.1 / x) := by
    rw [hY, he]
    field_simp [hx] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    have h'' : (- a.2.2.2.1 * y / x ^ 2) ^ 2 + a.1 * (a.2.2.2.1 / x) * (- a.2.2.2.1 * y / x ^ 2) + a.2.2.1 * (- a.2.2.2.1 * y / x ^ 2) = (a.2.2.2.1 / x) ^ 3 + a.2.1 * (a.2.2.2.1 / x) ^ 2 + a.2.2.2.1 * (a.2.2.2.1 / x) + a.2.2.2.2 := by
      rw [h1, h3, h6]
      linear_combination hkey
    exact h''
  · field_simp [hx]
  · field_simp [hx, ha4]
  · field_simp [hx, ha4] <;> ring
