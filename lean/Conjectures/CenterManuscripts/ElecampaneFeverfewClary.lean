import Mathlib

theorem Conjectures.CenterManuscripts.ElecampaneFeverfewClary : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y : ℚ, b ≠ 0 → x ≠ 0 → y ≠ 0 → (W (a, 0, b, 0, 0)).toAffine.Equation x y → ((W (a, 0, b, 0, 0)).toAffine.Equation 0 0 ∧ (W (a, 0, b, 0, 0)).toAffine.Equation 0 (- b) ∧ (W (a, 0, b, 0, 0)).c₄ = a ^ 4 - 24 * a * b ∧ (W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).c₄ = a ^ 4 + 216 * a * b ∧ (W (a, 0, b, 0, 0)).Δ = b ^ 3 * (a ^ 3 - 27 * b) ∧ (W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).Δ = b * (a ^ 3 - 27 * b) ^ 3 ∧ ((W (a, 0, b, 0, 0)).Δ ≠ 0 ↔ a ^ 3 - 27 * b ≠ 0) ∧ ((W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).Δ ≠ 0 ↔ a ^ 3 - 27 * b ≠ 0) ∧ (W (a, 0, b, 0, 0)).toAffine.Equation (- b * y / x ^ 2) (- b ^ 2 * y / x ^ 3) ∧ (W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).toAffine.Equation (x + b * (a * x + b) / x ^ 2) (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) ∧ ((y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) ^ 2 + a * (x + b * (a * x + b) / x ^ 2) * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) + b * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) = (x + b * (a * x + b) / x ^ 2) ^ 3 - 5 * a * b * (x + b * (a * x + b) / x ^ 2) - a ^ 3 * b - 7 * b ^ 2) ∧ (((- b * y / x ^ 2) + b * (a * (- b * y / x ^ 2) + b) / (- b * y / x ^ 2) ^ 2) = (x + b * (a * x + b) / x ^ 2)) ∧ (((- b ^ 2 * y / x ^ 3) - b * ((a * (- b * y / x ^ 2) + b) ^ 2 + (- b ^ 2 * y / x ^ 3) * (a * (- b * y / x ^ 2) + 2 * b)) / (- b * y / x ^ 2) ^ 3) = (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3)))) := by
  intro W a b x y hb hx hy hQ
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hEq : y ^ 2 + a * x * y + b * y = x ^ 3 := by
    rw [WeierstrassCurve.Affine.equation_iff] at hQ
    have hQ2 : y ^ 2 + a * x * y + b * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 0 := hQ
    linear_combination hQ2
  have hxp : (- b * y / x ^ 2) * x ^ 2 = - b * y := by field_simp
  have hyp : (- b ^ 2 * y / x ^ 3) * x ^ 3 = - b ^ 2 * y := by field_simp
  have hxp0 : (- b * y / x ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hy) hx2
  have hX : (x + b * (a * x + b) / x ^ 2) * x ^ 2 = x ^ 3 + a * b * x + b ^ 2 := by field_simp; ring
  have hY : (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) * x ^ 3 = x ^ 3 * y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) := by field_simp
  have hMap : (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) ^ 2 + a * (x + b * (a * x + b) / x ^ 2) * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) + b * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) = (x + b * (a * x + b) / x ^ 2) ^ 3 - 5 * a * b * (x + b * (a * x + b) / x ^ 2) - a ^ 3 * b - 7 * b ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hx)
    linear_combination ((x + b * (a * x + b) / x ^ 2) * a * x ^ 3 - a ^ 2 * b * x ^ 2 + (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) * x ^ 3 - 2 * a * b ^ 2 * x - a * b * x * y + b * x ^ 3 + x ^ 3 * y - b ^ 3 - 2 * b ^ 2 * y) * hY + (- a ^ 3 * b * x ^ 3 - (x + b * (a * x + b) / x ^ 2) ^ 2 * x ^ 4 - (x + b * (a * x + b) / x ^ 2) * a * b * x ^ 3 - (x + b * (a * x + b) / x ^ 2) * x ^ 5 - 3 * a ^ 2 * b ^ 2 * x ^ 2 - a ^ 2 * b * x ^ 2 * y + 3 * a * b * x ^ 4 + a * x ^ 4 * y - x ^ 6 - (x + b * (a * x + b) / x ^ 2) * b ^ 2 * x ^ 2 - 3 * a * b ^ 3 * x - 2 * a * b ^ 2 * x * y - 2 * b ^ 2 * x ^ 3 - b ^ 4) * hX + (a ^ 2 * b ^ 2 * x ^ 2 - 2 * a * b * x ^ 4 + x ^ 6 + 4 * a * b ^ 3 * x - 4 * b ^ 2 * x ^ 3 + 4 * b ^ 4) * hEq
  have hSum : (W (a, 0, b, 0, 0)).toAffine.Equation (- b * y / x ^ 2) (- b ^ 2 * y / x ^ 3) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- b ^ 2 * y / x ^ 3) ^ 2 + a * (- b * y / x ^ 2) * (- b ^ 2 * y / x ^ 3) + b * (- b ^ 2 * y / x ^ 3) = (- b * y / x ^ 2) ^ 3 + 0 * (- b * y / x ^ 2) ^ 2 + 0 * (- b * y / x ^ 2) + 0
    apply mul_left_cancel₀ (pow_ne_zero 6 hx)
    linear_combination (a * (- b * y / x ^ 2) * x ^ 3 + b * x ^ 3 + (- b ^ 2 * y / x ^ 3) * x ^ 3 - b ^ 2 * y) * hyp + (- (- b * y / x ^ 2) ^ 2 * x ^ 4 - a * b ^ 2 * x * y + b * (- b * y / x ^ 2) * x ^ 2 * y - b ^ 2 * y ^ 2) * hxp + (b ^ 3 * y) * hEq
  have hPoint : (W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).toAffine.Equation (x + b * (a * x + b) / x ^ 2) (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) ^ 2 + a * (x + b * (a * x + b) / x ^ 2) * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) + b * (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) = (x + b * (a * x + b) / x ^ 2) ^ 3 + 0 * (x + b * (a * x + b) / x ^ 2) ^ 2 + (- 5 * a * b) * (x + b * (a * x + b) / x ^ 2) + (- a ^ 3 * b - 7 * b ^ 2)
    linear_combination hMap
  have hDelta : (W (a, 0, b, 0, 0)).Δ = b ^ 3 * (a ^ 3 - 27 * b) := by
    show - (a ^ 2 + 4 * 0) ^ 2 * (a ^ 2 * 0 + 4 * 0 * 0 - a * b * 0 + 0 * b ^ 2 - 0 ^ 2) - 8 * (2 * 0 + a * b) ^ 3 - 27 * (b ^ 2 + 4 * 0) ^ 2 + 9 * (a ^ 2 + 4 * 0) * (2 * 0 + a * b) * (b ^ 2 + 4 * 0) = b ^ 3 * (a ^ 3 - 27 * b)
    ring
  have hDeltaP : (W (a, 0, b, - 5 * a * b, - a ^ 3 * b - 7 * b ^ 2)).Δ = b * (a ^ 3 - 27 * b) ^ 3 := by
    show - (a ^ 2 + 4 * 0) ^ 2 * (a ^ 2 * (- a ^ 3 * b - 7 * b ^ 2) + 4 * 0 * (- a ^ 3 * b - 7 * b ^ 2) - a * b * (- 5 * a * b) + 0 * b ^ 2 - (- 5 * a * b) ^ 2) - 8 * (2 * (- 5 * a * b) + a * b) ^ 3 - 27 * (b ^ 2 + 4 * (- a ^ 3 * b - 7 * b ^ 2)) ^ 2 + 9 * (a ^ 2 + 4 * 0) * (2 * (- 5 * a * b) + a * b) * (b ^ 2 + 4 * (- a ^ 3 * b - 7 * b ^ 2)) = b * (a ^ 3 - 27 * b) ^ 3
    ring
  have hXfrac : (x + b * (a * x + b) / x ^ 2) = (x ^ 3 + a * b * x + b ^ 2) / x ^ 2 := by field_simp; ring
  have hXpfrac : ((- b * y / x ^ 2) + b * (a * (- b * y / x ^ 2) + b) / (- b * y / x ^ 2) ^ 2) = ((- b * y / x ^ 2) ^ 3 + a * b * (- b * y / x ^ 2) + b ^ 2) / (- b * y / x ^ 2) ^ 2 := by field_simp; ring
  have hInvX : ((- b * y / x ^ 2) + b * (a * (- b * y / x ^ 2) + b) / (- b * y / x ^ 2) ^ 2) = (x + b * (a * x + b) / x ^ 2) := by
    rw [hXpfrac, hXfrac, div_eq_div_iff (pow_ne_zero 2 hxp0) hx2]
    apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    linear_combination (- a * b * (- b * y / x ^ 2) * x ^ 3 + a * b * x ^ 4 + (- b * y / x ^ 2) ^ 2 * x ^ 4 - (- b * y / x ^ 2) * x ^ 5 + a * b ^ 2 * x * y - b ^ 2 * (- b * y / x ^ 2) * x ^ 2 - b * (- b * y / x ^ 2) * x ^ 2 * y + b * x ^ 3 * y + b ^ 3 * y + b ^ 2 * y ^ 2) * hxp + (- b ^ 2 * x ^ 3 - b ^ 3 * y) * hEq
  have hYfrac : (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) = (x ^ 3 * y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b))) / x ^ 3 := by field_simp
  have hYpfrac : ((- b ^ 2 * y / x ^ 3) - b * ((a * (- b * y / x ^ 2) + b) ^ 2 + (- b ^ 2 * y / x ^ 3) * (a * (- b * y / x ^ 2) + 2 * b)) / (- b * y / x ^ 2) ^ 3) = ((- b * y / x ^ 2) ^ 3 * (- b ^ 2 * y / x ^ 3) - b * ((a * (- b * y / x ^ 2) + b) ^ 2 + (- b ^ 2 * y / x ^ 3) * (a * (- b * y / x ^ 2) + 2 * b))) / (- b * y / x ^ 2) ^ 3 := by field_simp; ring
  have hInvY : ((- b ^ 2 * y / x ^ 3) - b * ((a * (- b * y / x ^ 2) + b) ^ 2 + (- b ^ 2 * y / x ^ 3) * (a * (- b * y / x ^ 2) + 2 * b)) / (- b * y / x ^ 2) ^ 3) = (y - b * ((a * x + b) ^ 2 + y * (a * x + 2 * b)) / x ^ 3) := by
    rw [hYpfrac, hYfrac, div_eq_div_iff (pow_ne_zero 3 hxp0) hx3]
    apply mul_left_cancel₀ (pow_ne_zero 6 hx)
    linear_combination (- a * b * (- b * y / x ^ 2) * x ^ 6 + (- b * y / x ^ 2) ^ 3 * x ^ 6 - 2 * b ^ 2 * x ^ 6) * hyp + (a ^ 2 * b * (- b * y / x ^ 2) ^ 2 * x ^ 6 - a ^ 2 * b * (- b * y / x ^ 2) * x ^ 7 - a ^ 2 * b ^ 2 * (- b * y / x ^ 2) * x ^ 4 * y + a ^ 2 * b ^ 2 * x ^ 5 * y + 2 * a * b ^ 2 * (- b * y / x ^ 2) ^ 2 * x ^ 5 - 2 * a * b ^ 2 * x ^ 7 + a * b * (- b * y / x ^ 2) ^ 2 * x ^ 5 * y - (- b * y / x ^ 2) ^ 2 * x ^ 7 * y + a ^ 2 * b ^ 3 * x ^ 2 * y ^ 2 - 2 * a * b ^ 3 * (- b * y / x ^ 2) * x ^ 3 * y + a * b ^ 3 * x ^ 4 * y - a * b ^ 2 * (- b * y / x ^ 2) * x ^ 3 * y ^ 2 + b ^ 3 * (- b * y / x ^ 2) ^ 2 * x ^ 4 + b ^ 2 * (- b * y / x ^ 2) ^ 2 * x ^ 4 * y + b * (- b * y / x ^ 2) * x ^ 5 * y ^ 2 + 2 * a * b ^ 4 * x * y ^ 2 + a * b ^ 3 * x * y ^ 3 - b ^ 4 * (- b * y / x ^ 2) * x ^ 2 * y - b ^ 3 * (- b * y / x ^ 2) * x ^ 2 * y ^ 2 - b ^ 2 * x ^ 3 * y ^ 3 + b ^ 5 * y ^ 2 + b ^ 4 * y ^ 3) * hxp + (- a * b ^ 3 * x ^ 4 * y + b ^ 3 * x ^ 6 - a * b ^ 4 * x * y ^ 2 - b ^ 4 * x ^ 3 * y + b ^ 3 * x ^ 3 * y ^ 2 - b ^ 5 * y ^ 2) * hEq
  refine ⟨?_, ?_, ?_, ?_, hDelta, hDeltaP, ?_, ?_, hSum, hPoint, hMap, hInvX, hInvY⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + a * 0 * 0 + b * 0 = (0 : ℚ) ^ 3 + 0 * (0 : ℚ) ^ 2 + 0 * 0 + 0
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- b) ^ 2 + a * 0 * (- b) + b * (- b) = (0 : ℚ) ^ 3 + 0 * (0 : ℚ) ^ 2 + 0 * 0 + 0
    ring
  · show (a ^ 2 + 4 * 0) ^ 2 - 24 * (2 * 0 + a * b) = a ^ 4 - 24 * a * b
    ring
  · show (a ^ 2 + 4 * 0) ^ 2 - 24 * (2 * (- 5 * a * b) + a * b) = a ^ 4 + 216 * a * b
    ring
  · rw [hDelta]; simp [hb]
  · rw [hDeltaP]; simp [hb]
