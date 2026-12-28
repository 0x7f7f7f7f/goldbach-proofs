import Mathlib

theorem Conjectures.CenterManuscripts.PennyroyalWormwoodHornbeam : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a d x y U V : ℚ, a ≠ 0 → d ≠ 0 → a - d ≠ 0 → x ≠ 0 → 1 - y ≠ 0 → 1 + y ≠ 0 → a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 → (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation U V → U ≠ 0 → V ≠ 0 → 4 * U + (a - d) ≠ 0 → ((W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 + y) / (4 * (1 - y))) ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 + y) / (4 * (1 - y))) (- ((a - d) * (1 + y) / (4 * (x * (1 - y))))) ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 - y) / (4 * (1 + y))) ((a - d) * (1 - y) / (4 * (x * (1 + y)))) ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation 0 0 ∧ a * (0 : ℚ) ^ 2 + (1 : ℚ) ^ 2 = 1 + d * (0 : ℚ) ^ 2 * (1 : ℚ) ^ 2 ∧ a * (0 : ℚ) ^ 2 + (- 1 : ℚ) ^ 2 = 1 + d * (0 : ℚ) ^ 2 * (- 1 : ℚ) ^ 2 ∧ ((a - d) * (1 + y) / (4 * (1 - y))) ≠ 0 ∧ ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ≠ 0 ∧ ((a - d) * (1 + y) / (4 * (1 - y))) / ((a - d) * (1 + y) / (4 * (x * (1 - y)))) = x ∧ ((4 * ((a - d) * (1 + y) / (4 * (1 - y))) - (a - d)) / (4 * ((a - d) * (1 + y) / (4 * (1 - y))) + (a - d))) = y ∧ (4 * ((a - d) * (1 + y) / (4 * (1 - y))) + (a - d)) ≠ 0 ∧ a * (U / V) ^ 2 + ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 = 1 + d * (U / V) ^ 2 * ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 ∧ ((1 + ((4 * U - (a - d)) / (4 * U + (a - d)))) / (1 - ((4 * U - (a - d)) / (4 * U + (a - d))))) = 4 * U / (a - d) ∧ V * (U / V) = U ∧ V ^ 2 = U ^ 3 + ((a + d) / 2) * U ^ 2 + ((a - d) ^ 2 / 16) * U ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ = 2 * a + 2 * d ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ = (a - d) ^ 2 / 8 ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₆ = 0 ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₈ = - (a - d) ^ 4 / 256 ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₄ = a ^ 2 + 14 * a * d + d ^ 2 ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₆ = (a + d) * (a ^ 2 - 34 * a * d + d ^ 2) ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).Δ = a * d * (a - d) ^ 4 / 16 ∧ (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).Δ ≠ 0 ∧ a * (- x) ^ 2 + y ^ 2 = 1 + d * (- x) ^ 2 * y ^ 2 ∧ a * x ^ 2 + (- y) ^ 2 = 1 + d * x ^ 2 * (- y) ^ 2 ∧ ((a - d) * (1 + y) / (4 * (1 - y))) * ((a - d) * (1 - y) / (4 * (1 + y))) = (a - d) ^ 2 / 16 ∧ x * ((a - d) * (1 + y) / (4 * (x * (1 - y)))) = ((a - d) * (1 + y) / (4 * (1 - y))) ∧ (4 * ((a - d) * (1 + y) / (4 * (1 - y))) / (a - d)) = (1 + y) / (1 - y) ∧ (y = 0 → (a * x ^ 2 = 1 ∧ ((a - d) * (1 + y) / (4 * (1 - y))) = (a - d) / 4)) ∧ 1 - y ^ 2 = x ^ 2 * (a - d * y ^ 2) ∧ a ≠ d ∧ (x ^ 2 = 1 → a + y ^ 2 = 1 + d * y ^ 2))) := by
  intro W a d x y U V ha hd hs hx hy1 hy2 hSrc hM hU hV hDen
  have had : a ≠ d := by
    intro h
    apply hs
    rw [h]
    ring
  have hXF : ((a - d) * (1 + y) / (4 * (1 - y))) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero hs hy2
    · exact mul_ne_zero (by norm_num) hy1
  have hYF : ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero hs hy2
    · exact mul_ne_zero (by norm_num) (mul_ne_zero hx hy1)
  have hKey : ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ^ 2 = ((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y))) := by
    have hId : (64 * x ^ 2 * (1 - y) ^ 3) * (((a - d) * (1 + y) / (4 * (x * (1 - y)))) ^ 2 - (((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y))))) = - 4 * (a - d) ^ 2 * (1 + y) * (a * x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2) := by
      field_simp [hx, hy1]
      ring
    have h0 : (64 * x ^ 2 * (1 - y) ^ 3) * (((a - d) * (1 + y) / (4 * (x * (1 - y)))) ^ 2 - (((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y))))) = 0 := by
      rw [hId]
      linear_combination (- 4 * (a - d) ^ 2 * (1 + y)) * hSrc
    have h1 : ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ^ 2 - (((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y)))) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · norm_num at h4
          · exact absurd h4 (pow_ne_zero 2 hx)
        · exact absurd h3 (pow_ne_zero 3 hy1)
      · exact h2
    linear_combination h1
  have hKeyG : ((a - d) * (1 - y) / (4 * (x * (1 + y)))) ^ 2 = ((a - d) * (1 - y) / (4 * (1 + y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 - y) / (4 * (1 + y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 - y) / (4 * (1 + y))) := by
    have hId : (64 * x ^ 2 * (1 + y) ^ 3) * (((a - d) * (1 - y) / (4 * (x * (1 + y)))) ^ 2 - (((a - d) * (1 - y) / (4 * (1 + y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 - y) / (4 * (1 + y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 - y) / (4 * (1 + y))))) = 4 * (a - d) ^ 2 * (y - 1) * (a * x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2) := by
      field_simp [hx, hy2]
      ring
    have h0 : (64 * x ^ 2 * (1 + y) ^ 3) * (((a - d) * (1 - y) / (4 * (x * (1 + y)))) ^ 2 - (((a - d) * (1 - y) / (4 * (1 + y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 - y) / (4 * (1 + y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 - y) / (4 * (1 + y))))) = 0 := by
      rw [hId]
      linear_combination (4 * (a - d) ^ 2 * (y - 1)) * hSrc
    have h1 : ((a - d) * (1 - y) / (4 * (x * (1 + y)))) ^ 2 - (((a - d) * (1 - y) / (4 * (1 + y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 - y) / (4 * (1 + y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 - y) / (4 * (1 + y)))) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · norm_num at h4
          · exact absurd h4 (pow_ne_zero 2 hx)
        · exact absurd h3 (pow_ne_zero 3 hy2)
      · exact h2
    linear_combination h1
  have hFwd : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 + y) / (4 * (1 - y))) ((a - d) * (1 + y) / (4 * (x * (1 - y)))) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show ((a - d) * (1 + y) / (4 * (x * (1 - y)))) ^ 2 + 0 * ((a - d) * (1 + y) / (4 * (1 - y))) * ((a - d) * (1 + y) / (4 * (x * (1 - y)))) + 0 * ((a - d) * (1 + y) / (4 * (x * (1 - y)))) = ((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y))) + 0
    linear_combination hKey
  have hFwdNeg : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 + y) / (4 * (1 - y))) (- ((a - d) * (1 + y) / (4 * (x * (1 - y))))) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- ((a - d) * (1 + y) / (4 * (x * (1 - y))))) ^ 2 + 0 * ((a - d) * (1 + y) / (4 * (1 - y))) * (- ((a - d) * (1 + y) / (4 * (x * (1 - y))))) + 0 * (- ((a - d) * (1 + y) / (4 * (x * (1 - y))))) = ((a - d) * (1 + y) / (4 * (1 - y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 + y) / (4 * (1 - y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 + y) / (4 * (1 - y))) + 0
    linear_combination hKey
  have hG : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation ((a - d) * (1 - y) / (4 * (1 + y))) ((a - d) * (1 - y) / (4 * (x * (1 + y)))) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show ((a - d) * (1 - y) / (4 * (x * (1 + y)))) ^ 2 + 0 * ((a - d) * (1 - y) / (4 * (1 + y))) * ((a - d) * (1 - y) / (4 * (x * (1 + y)))) + 0 * ((a - d) * (1 - y) / (4 * (x * (1 + y)))) = ((a - d) * (1 - y) / (4 * (1 + y))) ^ 3 + ((a + d) / 2) * ((a - d) * (1 - y) / (4 * (1 + y))) ^ 2 + ((a - d) ^ 2 / 16) * ((a - d) * (1 - y) / (4 * (1 + y))) + 0
    linear_combination hKeyG
  have hPt : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * (0 : ℚ) * (0 : ℚ) + 0 * (0 : ℚ) = (0 : ℚ) ^ 3 + ((a + d) / 2) * (0 : ℚ) ^ 2 + ((a - d) ^ 2 / 16) * (0 : ℚ) + 0
    ring
  have hUV : V ^ 2 = U ^ 3 + ((a + d) / 2) * U ^ 2 + ((a - d) ^ 2 / 16) * U := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hConv : a * (U / V) ^ 2 + ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 = 1 + d * (U / V) ^ 2 * ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 := by
    have hId : (V ^ 2 * (4 * U + (a - d)) ^ 2) * (a * (U / V) ^ 2 + ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 - 1 - d * (U / V) ^ 2 * ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2) = - 16 * U * (a - d) * (V ^ 2 - (U ^ 3 + ((a + d) / 2) * U ^ 2 + ((a - d) ^ 2 / 16) * U)) := by
      field_simp [hV, hDen]
      ring
    have h0 : (V ^ 2 * (4 * U + (a - d)) ^ 2) * (a * (U / V) ^ 2 + ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 - 1 - d * (U / V) ^ 2 * ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2) = 0 := by
      rw [hId]
      linear_combination (- 16 * U * (a - d)) * hUV
    have h1 : a * (U / V) ^ 2 + ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 - 1 - d * (U / V) ^ 2 * ((4 * U - (a - d)) / (4 * U + (a - d))) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 (pow_ne_zero 2 hV)
        · exact absurd h3 (pow_ne_zero 2 hDen)
      · exact h2
    linear_combination h1
  have hRecX : ((a - d) * (1 + y) / (4 * (1 - y))) / ((a - d) * (1 + y) / (4 * (x * (1 - y)))) = x := by
    field_simp [hx, hy1, hs, hy2]
  have hDenF : (4 * ((a - d) * (1 + y) / (4 * (1 - y))) + (a - d)) ≠ 0 := by
    have hId : 4 * ((a - d) * (1 + y) / (4 * (1 - y))) + (a - d) = 2 * (a - d) / (1 - y) := by
      field_simp [hy1]
      ring
    rw [hId]
    exact div_ne_zero (mul_ne_zero (by norm_num) hs) hy1
  have hRecY : ((4 * ((a - d) * (1 + y) / (4 * (1 - y))) - (a - d)) / (4 * ((a - d) * (1 + y) / (4 * (1 - y))) + (a - d))) = y := by
    field_simp [hy1, hs]
    ring
  have hRatio : ((1 + ((4 * U - (a - d)) / (4 * U + (a - d)))) / (1 - ((4 * U - (a - d)) / (4 * U + (a - d))))) = 4 * U / (a - d) := by
    field_simp [hDen, hs, hU]
    ring
  have hVX : V * (U / V) = U := by
    field_simp [hV]
  have hB2 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ = 2 * a + 2 * d := by
    show (0 ^ 2 + 4 * ((a + d) / 2)) = 2 * a + 2 * d
    ring
  have hB4 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ = (a - d) ^ 2 / 8 := by
    show (2 * ((a - d) ^ 2 / 16) + 0 * 0) = (a - d) ^ 2 / 8
    ring
  have hB6 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₆ = 0 := by
    show (0 ^ 2 + 4 * 0) = 0
    ring
  have hB8 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₈ = - (a - d) ^ 4 / 256 := by
    show (0 ^ 2 * 0 + 4 * ((a + d) / 2) * 0 - 0 * 0 * ((a - d) ^ 2 / 16) + ((a + d) / 2) * 0 ^ 2 - ((a - d) ^ 2 / 16) ^ 2) = - (a - d) ^ 4 / 256
    ring
  have hC4 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₄ = a ^ 2 + 14 * a * d + d ^ 2 := by
    have hrw : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₄ = (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ ^ 2 - 24 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ := rfl
    rw [hrw, hB2, hB4]
    ring
  have hC6 : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₆ = (a + d) * (a ^ 2 - 34 * a * d + d ^ 2) := by
    have hrw : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).c₆ = - (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ ^ 3 + 36 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ - 216 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₆ := rfl
    rw [hrw, hB2, hB4, hB6]
    ring
  have hDelta : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).Δ = a * d * (a - d) ^ 4 / 16 := by
    have hrw : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).Δ = - (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ ^ 2 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₈ - 8 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ ^ 3 - 27 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₆ ^ 2 + 9 * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₂ * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₄ * (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).b₆ := rfl
    rw [hrw, hB2, hB4, hB6, hB8]
    ring
  have hDeltaNe : (W (0, ((a + d) / 2), 0, ((a - d) ^ 2 / 16), 0)).Δ ≠ 0 := by
    rw [hDelta]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hd) (pow_ne_zero 4 hs)) (by norm_num)
  have hNegX : a * (- x) ^ 2 + y ^ 2 = 1 + d * (- x) ^ 2 * y ^ 2 := by linear_combination hSrc
  have hNegY : a * x ^ 2 + (- y) ^ 2 = 1 + d * x ^ 2 * (- y) ^ 2 := by linear_combination hSrc
  have hProd : ((a - d) * (1 + y) / (4 * (1 - y))) * ((a - d) * (1 - y) / (4 * (1 + y))) = (a - d) ^ 2 / 16 := by
    field_simp [hy1, hy2]
    ring
  have hXY : x * ((a - d) * (1 + y) / (4 * (x * (1 - y)))) = ((a - d) * (1 + y) / (4 * (1 - y))) := by
    field_simp [hx, hy1]
  have hFour : (4 * ((a - d) * (1 + y) / (4 * (1 - y))) / (a - d)) = (1 + y) / (1 - y) := by
    field_simp [hy1, hs]
  have hY0 : y = 0 → (a * x ^ 2 = 1 ∧ ((a - d) * (1 + y) / (4 * (1 - y))) = (a - d) / 4) := by
    intro hy
    constructor
    · rw [hy] at hSrc
      linear_combination hSrc
    · rw [hy]
      ring
  have hFact : 1 - y ^ 2 = x ^ 2 * (a - d * y ^ 2) := by linear_combination - hSrc
  have hX1 : x ^ 2 = 1 → a + y ^ 2 = 1 + d * y ^ 2 := by
    intro hx1
    linear_combination hSrc - (a - d * y ^ 2) * hx1
  exact ⟨hFwd, hFwdNeg, hG, hPt, by ring, by ring, hXF, hYF, hRecX, hRecY, hDenF, hConv, hRatio, hVX, hUV, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaNe, hNegX, hNegY, hProd, hXY, hFour, hY0, hFact, had, hX1⟩
