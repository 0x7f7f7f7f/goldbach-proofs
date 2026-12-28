import Mathlib

theorem Conjectures.CenterManuscripts.ToadflaxPimpernelStitchwort : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ d x y U V : ℚ, d ^ 3 - 1 ≠ 0 → x ^ 3 + y ^ 3 + 1 = 3 * d * x * y → x + y + d ≠ 0 → (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation U V → U ≠ 0 → ((W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation ((12 * (d ^ 3 - 1)) / (x + y + d)) (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation ((12 * (d ^ 3 - 1)) / (x + y + d)) (- (36 * (d ^ 3 - 1) * (x - y) / (x + y + d))) ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation (12 * (d ^ 2 + d + 1)) (36 * (d ^ 2 + d + 1)) ∧ (0 : ℚ) ^ 3 + (- 1 : ℚ) ^ 3 + 1 = 3 * d * 0 * (- 1) ∧ (- 1 : ℚ) ^ 3 + (0 : ℚ) ^ 3 + 1 = 3 * d * (- 1) * 0 ∧ (12 * (d ^ 3 - 1)) ≠ 0 ∧ d ≠ 1 ∧ ((12 * (d ^ 3 - 1)) / (x + y + d)) ≠ 0 ∧ ((((12 * (d ^ 3 - 1)) / ((12 * (d ^ 3 - 1)) / (x + y + d)) - d) + (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) / (3 * ((12 * (d ^ 3 - 1)) / (x + y + d)))) / 2) = x ∧ ((((12 * (d ^ 3 - 1)) / ((12 * (d ^ 3 - 1)) / (x + y + d)) - d) - (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) / (3 * ((12 * (d ^ 3 - 1)) / (x + y + d)))) / 2) = y ∧ ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) ^ 3 + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ^ 3 + 1 = 3 * d * ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) * ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ∧ ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) + d = (12 * (d ^ 3 - 1)) / U ∧ ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) - ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) = V / (3 * U) ∧ V ^ 2 = U ^ 3 + (- 27 * d ^ 2) * U ^ 2 + (216 * d * (d ^ 3 - 1)) * U + (- 432 * (d ^ 3 - 1) ^ 2) ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₂ = - 108 * d ^ 2 ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₄ = 432 * d * (d ^ 3 - 1) ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₆ = - 1728 * (d ^ 3 - 1) ^ 2 ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₈ = 0 ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).c₄ = 1296 * d * (d ^ 3 + 8) ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).Δ = 80621568 * (d ^ 3 - 1) ^ 3 ∧ (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).Δ ≠ 0 ∧ (x = y → (2 * x ^ 3 + 1 = 3 * d * x ^ 2 ∧ (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) = 0)) ∧ y ^ 3 + x ^ 3 + 1 = 3 * d * y * x ∧ ((12 * (d ^ 3 - 1)) / (x + y + d)) * (x + y + d) = (12 * (d ^ 3 - 1)) ∧ (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) * (x + y + d) = 3 * (12 * (d ^ 3 - 1)) * (x - y) ∧ ((36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) = 0 ↔ x = y))) := by
  intro W d x y U V hk hSrc hw hM hU
  have hd1 : d ≠ 1 := by
    intro hd
    apply hk
    rw [hd]
    ring
  have hAl : (12 * (d ^ 3 - 1)) ≠ 0 := mul_ne_zero (by norm_num) hk
  have hUf : ((12 * (d ^ 3 - 1)) / (x + y + d)) ≠ 0 := div_ne_zero hAl hw
  have hKey : (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ^ 2 = ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2) := by
    have hId : (x + y + d) ^ 3 * ((36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ^ 2 - (((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2))) = 1728 * (d ^ 3 - 1) ^ 2 * (x ^ 3 + y ^ 3 + 1 - 3 * d * x * y) := by
      field_simp [hw]
      ring
    have h0 : (x + y + d) ^ 3 * ((36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ^ 2 - (((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2))) = 0 := by
      rw [hId]
      linear_combination (1728 * (d ^ 3 - 1) ^ 2) * hSrc
    have h1 : (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ^ 2 - (((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2)) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero 3 hw)
      · exact h2
    linear_combination h1
  have hFwd : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation ((12 * (d ^ 3 - 1)) / (x + y + d)) (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) ^ 2 + 0 * ((12 * (d ^ 3 - 1)) / (x + y + d)) * (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) + 0 * (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) = ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2)
    linear_combination hKey
  have hFwdNeg : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation ((12 * (d ^ 3 - 1)) / (x + y + d)) (- (36 * (d ^ 3 - 1) * (x - y) / (x + y + d))) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (36 * (d ^ 3 - 1) * (x - y) / (x + y + d))) ^ 2 + 0 * ((12 * (d ^ 3 - 1)) / (x + y + d)) * (- (36 * (d ^ 3 - 1) * (x - y) / (x + y + d))) + 0 * (- (36 * (d ^ 3 - 1) * (x - y) / (x + y + d))) = ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 3 + (- 27 * d ^ 2) * ((12 * (d ^ 3 - 1)) / (x + y + d)) ^ 2 + (216 * d * (d ^ 3 - 1)) * ((12 * (d ^ 3 - 1)) / (x + y + d)) + (- 432 * (d ^ 3 - 1) ^ 2)
    linear_combination hKey
  have hPt : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).toAffine.Equation (12 * (d ^ 2 + d + 1)) (36 * (d ^ 2 + d + 1)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (36 * (d ^ 2 + d + 1)) ^ 2 + 0 * (12 * (d ^ 2 + d + 1)) * (36 * (d ^ 2 + d + 1)) + 0 * (36 * (d ^ 2 + d + 1)) = (12 * (d ^ 2 + d + 1)) ^ 3 + (- 27 * d ^ 2) * (12 * (d ^ 2 + d + 1)) ^ 2 + (216 * d * (d ^ 3 - 1)) * (12 * (d ^ 2 + d + 1)) + (- 432 * (d ^ 3 - 1) ^ 2)
    ring
  have hUV : V ^ 2 = U ^ 3 + (- 27 * d ^ 2) * U ^ 2 + (216 * d * (d ^ 3 - 1)) * U + (- 432 * (d ^ 3 - 1) ^ 2) := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hConv : ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) ^ 3 + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ^ 3 + 1 = 3 * d * ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) * ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) := by
    have hId : U ^ 3 * (((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) ^ 3 + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ^ 3 + 1 - 3 * d * ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) * ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2)) = (d ^ 3 - 1) * (V ^ 2 - (U ^ 3 + (- 27 * d ^ 2) * U ^ 2 + (216 * d * (d ^ 3 - 1)) * U + (- 432 * (d ^ 3 - 1) ^ 2))) := by
      field_simp [hU]
      ring
    have h0 : U ^ 3 * (((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) ^ 3 + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ^ 3 + 1 - 3 * d * ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) * ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2)) = 0 := by
      rw [hId]
      linear_combination (d ^ 3 - 1) * hUV
    have h1 : ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) ^ 3 + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) ^ 3 + 1 - 3 * d * ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) * ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero 3 hU)
      · exact h2
    linear_combination h1
  have hRecX : ((((12 * (d ^ 3 - 1)) / ((12 * (d ^ 3 - 1)) / (x + y + d)) - d) + (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) / (3 * ((12 * (d ^ 3 - 1)) / (x + y + d)))) / 2) = x := by
    field_simp [hw, hk]
    ring
  have hRecY : ((((12 * (d ^ 3 - 1)) / ((12 * (d ^ 3 - 1)) / (x + y + d)) - d) - (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) / (3 * ((12 * (d ^ 3 - 1)) / (x + y + d)))) / 2) = y := by
    field_simp [hw, hk]
    ring
  have hSumR : ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) + ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) + d = (12 * (d ^ 3 - 1)) / U := by
    field_simp [hU]
    ring
  have hDiffR : ((((12 * (d ^ 3 - 1)) / U - d) + V / (3 * U)) / 2) - ((((12 * (d ^ 3 - 1)) / U - d) - V / (3 * U)) / 2) = V / (3 * U) := by
    field_simp [hU]
    ring
  have hB2 : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₂ = - 108 * d ^ 2 := by
    show (0 ^ 2 + 4 * (- 27 * d ^ 2)) = - 108 * d ^ 2
    ring
  have hB4 : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₄ = 432 * d * (d ^ 3 - 1) := by
    show (2 * (216 * d * (d ^ 3 - 1)) + 0 * 0) = 432 * d * (d ^ 3 - 1)
    ring
  have hB6 : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₆ = - 1728 * (d ^ 3 - 1) ^ 2 := by
    show (0 ^ 2 + 4 * (- 432 * (d ^ 3 - 1) ^ 2)) = - 1728 * (d ^ 3 - 1) ^ 2
    ring
  have hB8 : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₈ = 0 := by
    show (0 ^ 2 * (- 432 * (d ^ 3 - 1) ^ 2) + 4 * (- 27 * d ^ 2) * (- 432 * (d ^ 3 - 1) ^ 2) - 0 * 0 * (216 * d * (d ^ 3 - 1)) + (- 27 * d ^ 2) * 0 ^ 2 - (216 * d * (d ^ 3 - 1)) ^ 2) = 0
    ring
  have hC4 : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).c₄ = 1296 * d * (d ^ 3 + 8) := by
    have hrw : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).c₄ = (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₂ ^ 2 - 24 * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₄ := rfl
    rw [hrw, hB2, hB4]
    ring
  have hDelta : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).Δ = 80621568 * (d ^ 3 - 1) ^ 3 := by
    have hrw : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).Δ = - (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₂ ^ 2 * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₈ - 8 * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₄ ^ 3 - 27 * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₆ ^ 2 + 9 * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₂ * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₄ * (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).b₆ := rfl
    rw [hrw, hB2, hB4, hB6, hB8]
    ring
  have hDeltaNe : (W (0, (- 27 * d ^ 2), 0, (216 * d * (d ^ 3 - 1)), (- 432 * (d ^ 3 - 1) ^ 2))).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hk)
  have hEqXY : x = y → (2 * x ^ 3 + 1 = 3 * d * x ^ 2 ∧ (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) = 0) := by
    intro hxy
    constructor
    · linear_combination hSrc + (x ^ 2 + x * y + y ^ 2 - 3 * d * x) * hxy
    · rw [hxy]
      simp
  have hSwap : y ^ 3 + x ^ 3 + 1 = 3 * d * y * x := by linear_combination hSrc
  have hUfMul : ((12 * (d ^ 3 - 1)) / (x + y + d)) * (x + y + d) = (12 * (d ^ 3 - 1)) := by
    field_simp [hw]
  have hVfMul : (36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) * (x + y + d) = 3 * (12 * (d ^ 3 - 1)) * (x - y) := by
    field_simp [hw]
    ring
  have hVf0 : ((36 * (d ^ 3 - 1) * (x - y) / (x + y + d)) = 0 ↔ x = y) := by
    constructor
    · intro hv
      have h1 : 3 * (12 * (d ^ 3 - 1)) * (x - y) = 0 := by
        have h2 := hVfMul
        rw [hv] at h2
        linear_combination - h2
      have h3 : x - y = 0 := by
        rcases mul_eq_zero.mp h1 with h4 | h4
        · rcases mul_eq_zero.mp h4 with h5 | h5
          · norm_num at h5
          · exact absurd h5 hAl
        · exact h4
      linear_combination h3
    · intro hxy
      rw [hxy]
      simp
  exact ⟨hFwd, hFwdNeg, hPt, by ring, by ring, hAl, hd1, hUf, hRecX, hRecY, hConv, hSumR, hDiffR, hUV, hB2, hB4, hB6, hB8, hC4, hDelta, hDeltaNe, hEqXY, hSwap, hUfMul, hVfMul, hVf0⟩
