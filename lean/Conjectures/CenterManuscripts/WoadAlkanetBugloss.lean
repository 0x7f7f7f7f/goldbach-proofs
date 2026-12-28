import Mathlib

theorem Conjectures.CenterManuscripts.WoadAlkanetBugloss : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y : ℚ, b ≠ 0 → b * y ^ 2 = x ^ 3 + a * x ^ 2 + x → ((W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (y / b) ∧ (W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation 0 0 ∧ (W (0, a / b, 0, 1 / b ^ 2, 0)).c₄ = 16 * (a ^ 2 - 3) / b ^ 2 ∧ (W (0, a / b, 0, 1 / b ^ 2, 0)).c₆ = 32 * a * (9 - 2 * a ^ 2) / b ^ 3 ∧ (W (0, a / b, 0, 1 / b ^ 2, 0)).Δ = 16 * (a ^ 2 - 4) / b ^ 6 ∧ ((W (0, a / b, 0, 1 / b ^ 2, 0)).Δ ≠ 0 ↔ a ^ 2 ≠ 4) ∧ (b * (- y) ^ 2 = x ^ 3 + a * x ^ 2 + x) ∧ (W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (- (y / b)) ∧ (x = 0 → y = 0) ∧ (y = 0 → (x = 0 ∨ x ^ 2 + a * x + 1 = 0)) ∧ ((W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (y / b) ↔ b * y ^ 2 = x ^ 3 + a * x ^ 2 + x) ∧ ((x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + a * x + 1)) = (x ^ 2 - 1) ^ 2 / (4 * b * y ^ 2)) ∧ (W (0, - (a / b), 0, 1 / b ^ 2, 0)).toAffine.Equation 0 0 ∧ (W (0, - (a / b), 0, 1 / b ^ 2, 0)).c₄ = 16 * (a ^ 2 - 3) / b ^ 2 ∧ (W (0, - (a / b), 0, 1 / b ^ 2, 0)).c₆ = - (32 * a * (9 - 2 * a ^ 2) / b ^ 3) ∧ (W (0, - (a / b), 0, 1 / b ^ 2, 0)).Δ = 16 * (a ^ 2 - 4) / b ^ 6)) := by
  intro W a b x y hb hM
  have hL : (y / b) ^ 2 + 0 * (x / b) * (y / b) + 0 * (y / b) = (b * y ^ 2) / b ^ 3 := by
    field_simp
    ring
  have hR : (x / b) ^ 3 + (a / b) * (x / b) ^ 2 + (1 / b ^ 2) * (x / b) + 0 = (x ^ 3 + a * x ^ 2 + x) / b ^ 3 := by
    field_simp
    ring
  have hTrans : (W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (y / b) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (y / b) ^ 2 + 0 * (x / b) * (y / b) + 0 * (y / b) = (x / b) ^ 3 + (a / b) * (x / b) ^ 2 + (1 / b ^ 2) * (x / b) + 0
    rw [hL, hR, hM]
  have hNegW : (W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (- (y / b)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (y / b)) ^ 2 + 0 * (x / b) * (- (y / b)) + 0 * (- (y / b)) = (x / b) ^ 3 + (a / b) * (x / b) ^ 2 + (1 / b ^ 2) * (x / b) + 0
    have hLn : (- (y / b)) ^ 2 + 0 * (x / b) * (- (y / b)) + 0 * (- (y / b)) = (b * y ^ 2) / b ^ 3 := by
      field_simp
      ring
    rw [hLn, hR, hM]
  have hC4 : (W (0, a / b, 0, 1 / b ^ 2, 0)).c₄ = 16 * (a ^ 2 - 3) / b ^ 2 := by
    show (0 ^ 2 + 4 * (a / b)) ^ 2 - 24 * (2 * (1 / b ^ 2) + 0 * 0) = 16 * (a ^ 2 - 3) / b ^ 2
    field_simp
    ring
  have hC6 : (W (0, a / b, 0, 1 / b ^ 2, 0)).c₆ = 32 * a * (9 - 2 * a ^ 2) / b ^ 3 := by
    show - (0 ^ 2 + 4 * (a / b)) ^ 3 + 36 * (0 ^ 2 + 4 * (a / b)) * (2 * (1 / b ^ 2) + 0 * 0) - 216 * (0 ^ 2 + 4 * 0) = 32 * a * (9 - 2 * a ^ 2) / b ^ 3
    field_simp
    ring
  have hDelta : (W (0, a / b, 0, 1 / b ^ 2, 0)).Δ = 16 * (a ^ 2 - 4) / b ^ 6 := by
    show - (0 ^ 2 + 4 * (a / b)) ^ 2 * (0 ^ 2 * 0 + 4 * (a / b) * 0 - 0 * 0 * (1 / b ^ 2) + (a / b) * 0 ^ 2 - (1 / b ^ 2) ^ 2) - 8 * (2 * (1 / b ^ 2) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 + 9 * (0 ^ 2 + 4 * (a / b)) * (2 * (1 / b ^ 2) + 0 * 0) * (0 ^ 2 + 4 * 0) = 16 * (a ^ 2 - 4) / b ^ 6
    field_simp
    ring
  have hDeltaIff : (W (0, a / b, 0, 1 / b ^ 2, 0)).Δ ≠ 0 ↔ a ^ 2 ≠ 4 := by
    rw [hDelta]
    constructor
    · intro h h4
      apply h
      rw [h4]
      norm_num
    · intro h4
      exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h4)) (pow_ne_zero 6 hb)
  have hSC4 : (W (0, - (a / b), 0, 1 / b ^ 2, 0)).c₄ = 16 * (a ^ 2 - 3) / b ^ 2 := by
    show (0 ^ 2 + 4 * (- (a / b))) ^ 2 - 24 * (2 * (1 / b ^ 2) + 0 * 0) = 16 * (a ^ 2 - 3) / b ^ 2
    field_simp
    ring
  have hSC6 : (W (0, - (a / b), 0, 1 / b ^ 2, 0)).c₆ = - (32 * a * (9 - 2 * a ^ 2) / b ^ 3) := by
    show - (0 ^ 2 + 4 * (- (a / b))) ^ 3 + 36 * (0 ^ 2 + 4 * (- (a / b))) * (2 * (1 / b ^ 2) + 0 * 0) - 216 * (0 ^ 2 + 4 * 0) = - (32 * a * (9 - 2 * a ^ 2) / b ^ 3)
    field_simp
    ring
  have hSDelta : (W (0, - (a / b), 0, 1 / b ^ 2, 0)).Δ = 16 * (a ^ 2 - 4) / b ^ 6 := by
    show - (0 ^ 2 + 4 * (- (a / b))) ^ 2 * (0 ^ 2 * 0 + 4 * (- (a / b)) * 0 - 0 * 0 * (1 / b ^ 2) + (- (a / b)) * 0 ^ 2 - (1 / b ^ 2) ^ 2) - 8 * (2 * (1 / b ^ 2) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 + 9 * (0 ^ 2 + 4 * (- (a / b))) * (2 * (1 / b ^ 2) + 0 * 0) * (0 ^ 2 + 4 * 0) = 16 * (a ^ 2 - 4) / b ^ 6
    field_simp
    ring
  have hIff : (W (0, a / b, 0, 1 / b ^ 2, 0)).toAffine.Equation (x / b) (y / b) ↔ b * y ^ 2 = x ^ 3 + a * x ^ 2 + x := by
    constructor
    · intro h
      rw [WeierstrassCurve.Affine.equation_iff] at h
      have hEq : (y / b) ^ 2 + 0 * (x / b) * (y / b) + 0 * (y / b) = (x / b) ^ 3 + (a / b) * (x / b) ^ 2 + (1 / b ^ 2) * (x / b) + 0 := h
      rw [hL, hR] at hEq
      have hCross := (div_eq_div_iff (pow_ne_zero 3 hb) (pow_ne_zero 3 hb)).mp hEq
      apply mul_right_cancel₀ (pow_ne_zero 3 hb)
      linear_combination hCross
    · intro _
      exact hTrans
  have hX0 : x = 0 → y = 0 := by
    intro hx
    subst hx
    have h1 : b * y ^ 2 = 0 := by linear_combination hM
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hb
    · exact (pow_eq_zero_iff (by norm_num)).mp h
  have hY0 : y = 0 → (x = 0 ∨ x ^ 2 + a * x + 1 = 0) := by
    intro hy
    subst hy
    have h1 : x * (x ^ 2 + a * x + 1) = 0 := by linear_combination - hM
    exact mul_eq_zero.mp h1
  refine ⟨hTrans, ?_, hC4, hC6, hDelta, hDeltaIff, ?_, hNegW, hX0, hY0, hIff, ?_, ?_, hSC4, hSC6, hSDelta⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + (a / b) * (0 : ℚ) ^ 2 + (1 / b ^ 2) * 0 + 0
    ring
  · linear_combination hM
  · have hDen : 4 * x * (x ^ 2 + a * x + 1) = 4 * b * y ^ 2 := by linear_combination - 4 * hM
    rw [hDen]
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + (- (a / b)) * (0 : ℚ) ^ 2 + (1 / b ^ 2) * 0 + 0
    ring
