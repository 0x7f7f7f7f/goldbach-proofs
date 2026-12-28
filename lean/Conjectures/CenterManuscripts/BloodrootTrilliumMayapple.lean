import Mathlib

theorem Conjectures.CenterManuscripts.BloodrootTrilliumMayapple : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y U V : ℚ, b ≠ 0 → a - b ≠ 0 → a + b ≠ 0 → x ≠ 0 → y + b ≠ 0 → y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + b ^ 2 → (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation U V → U ≠ 0 → V ≠ 0 → U + 2 * a ≠ 0 → ((W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (2 * b * (y + b) / x ^ 2) (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (2 * b * (y + b) / x ^ 2) (- (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3)) ∧ y ^ 2 = (- x) ^ 4 + 2 * a * (- x) ^ 2 + b ^ 2 ∧ b ^ 2 = (0 : ℚ) ^ 4 + 2 * a * (0 : ℚ) ^ 2 + b ^ 2 ∧ (2 * b * (y + b) / x ^ 2) ≠ 0 ∧ (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ≠ 0 ∧ (2 * b * (y + b) / x ^ 2) ≠ 2 * b ∧ (2 * b * (y + b) / x ^ 2) ≠ - 2 * b ∧ (2 * b * (y + b) / x ^ 2) ≠ - 2 * a ∧ (4 * a * b + 2 * b * (2 * b * (y + b) / x ^ 2)) / (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) = x ∧ (2 * b * (y + b) / x ^ 2) / (2 * b) * x ^ 2 - b = y ∧ (2 * b * U * (U + 2 * a) ^ 2 / V ^ 2 - b) ^ 2 = (2 * b * (U + 2 * a) / V) ^ 4 + 2 * a * (2 * b * (U + 2 * a) / V) ^ 2 + b ^ 2 ∧ (2 * b * (U + 2 * a) / V) ≠ 0 ∧ V ^ 2 = U ^ 3 + (2 * a) * U ^ 2 + (- 4 * b ^ 2) * U + (- 8 * a * b ^ 2) ∧ V ^ 2 = (U + 2 * a) * (U - 2 * b) * (U + 2 * b) ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (- 2 * a) 0 ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ = 8 * a ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ = - 8 * b ^ 2 ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₆ = - 32 * a * b ^ 2 ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₈ = - 16 * b ^ 2 * (4 * a ^ 2 + b ^ 2) ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₄ = 64 * (a ^ 2 + 3 * b ^ 2) ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₆ = - 512 * a * (a ^ 2 - 9 * b ^ 2) ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).Δ = 4096 * b ^ 2 * (a - b) ^ 2 * (a + b) ^ 2 ∧ (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).Δ ≠ 0 ∧ a ^ 2 - b ^ 2 ≠ 0)) := by
  intro W a b x y U V hb hab1 hab2 hx hyb hSrc hM hU hV hUa
  have habsq : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h
    have h0 : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hab1 h1
    · exact hab2 h1
  have hFac : a * x ^ 2 + b * y + b ^ 2 ≠ 0 := by
    intro h
    have h0 : (a ^ 2 - b ^ 2) * x ^ 4 = 0 := by
      linear_combination b ^ 2 * hSrc + (- b * y + a * x ^ 2 + b ^ 2) * h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact habsq h1
    · exact absurd h1 (pow_ne_zero 4 hx)
  have hX : (2 * b * (y + b) / x ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hyb) (pow_ne_zero 2 hx)
  have hY : (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hFac) (pow_ne_zero 3 hx)
  have hX2b : (2 * b * (y + b) / x ^ 2) ≠ 2 * b := by
    intro h
    have hId : x ^ 2 * ((2 * b * (y + b) / x ^ 2) - 2 * b) = 2 * b * (y + b - x ^ 2) := by
      field_simp [hx] <;> ring
    rw [h] at hId
    have h1 : 2 * b * (y + b - x ^ 2) = 0 := by linear_combination - hId
    have h2 : y + b - x ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (mul_ne_zero (by norm_num) hb)
      · exact h3
    have h0 : (a + b) * x ^ 2 = 0 := by
      linear_combination (- 1 / 2) * hSrc + ((y - b + x ^ 2) / 2) * h2
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact hab2 h3
    · exact absurd h3 (pow_ne_zero 2 hx)
  have hXneg2b : (2 * b * (y + b) / x ^ 2) ≠ - 2 * b := by
    intro h
    have hId : x ^ 2 * ((2 * b * (y + b) / x ^ 2) - (- 2 * b)) = 2 * b * (y + b + x ^ 2) := by
      field_simp [hx] <;> ring
    rw [h] at hId
    have h1 : 2 * b * (y + b + x ^ 2) = 0 := by
      have hId2 : x ^ 2 * ((- 2 * b) - (- 2 * b)) = 2 * b * (y + b + x ^ 2) := hId
      linear_combination - hId2
    have h2 : y + b + x ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (mul_ne_zero (by norm_num) hb)
      · exact h3
    have h0 : (a - b) * x ^ 2 = 0 := by
      linear_combination (- 1 / 2) * hSrc + ((y - b - x ^ 2) / 2) * h2
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact hab1 h3
    · exact absurd h3 (pow_ne_zero 2 hx)
  have hXneg2a : (2 * b * (y + b) / x ^ 2) ≠ - 2 * a := by
    intro h
    have hId : x ^ 2 * ((2 * b * (y + b) / x ^ 2) - (- 2 * a)) = 2 * (a * x ^ 2 + b * y + b ^ 2) := by
      field_simp [hx] <;> ring
    rw [h] at hId
    have h1 : a * x ^ 2 + b * y + b ^ 2 = 0 := by
      have hId2 : x ^ 2 * ((- 2 * a) - (- 2 * a)) = 2 * (a * x ^ 2 + b * y + b ^ 2) := hId
      linear_combination (- 1 / 2) * hId2
    exact hFac h1
  have hKey : (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ^ 2 = ((2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2)) := by
    have hId : (x ^ 6) * ((4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ^ 2 - ((2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2))) = - (8 * b ^ 2 * (a * x ^ 2 + b * y + b ^ 2)) * (y ^ 2 - (x ^ 4 + 2 * a * x ^ 2 + b ^ 2)) := by
      field_simp [hx] <;> ring
    have h0 : (x ^ 6) * ((4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ^ 2 - ((2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2))) = 0 := by
      rw [hId]
      linear_combination (- (8 * b ^ 2 * (a * x ^ 2 + b * y + b ^ 2))) * hSrc
    have h1 : (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ^ 2 - ((2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2)) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero 6 hx)
      · exact h2
    linear_combination h1
  have hFwd : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (2 * b * (y + b) / x ^ 2) (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) ^ 2 + 0 * (2 * b * (y + b) / x ^ 2) * (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) + 0 * (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) = (2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2)
    linear_combination hKey
  have hFwdNeg : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (2 * b * (y + b) / x ^ 2) (- (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3)) ^ 2 + 0 * (2 * b * (y + b) / x ^ 2) * (- (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3)) + 0 * (- (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3)) = (2 * b * (y + b) / x ^ 2) ^ 3 + (2 * a) * (2 * b * (y + b) / x ^ 2) ^ 2 + (- 4 * b ^ 2) * (2 * b * (y + b) / x ^ 2) + (- 8 * a * b ^ 2)
    linear_combination hKey
  have hRoot : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).toAffine.Equation (- 2 * a) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * (- 2 * a) * (0 : ℚ) + 0 * (0 : ℚ) = (- 2 * a) ^ 3 + (2 * a) * (- 2 * a) ^ 2 + (- 4 * b ^ 2) * (- 2 * a) + (- 8 * a * b ^ 2)
    ring
  have hUV : V ^ 2 = (U ^ 3 + (2 * a) * U ^ 2 + (- 4 * b ^ 2) * U + (- 8 * a * b ^ 2)) := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hConv : (2 * b * U * (U + 2 * a) ^ 2 / V ^ 2 - b) ^ 2 = (2 * b * (U + 2 * a) / V) ^ 4 + 2 * a * (2 * b * (U + 2 * a) / V) ^ 2 + b ^ 2 := by
    have hId : (V ^ 4) * ((2 * b * U * (U + 2 * a) ^ 2 / V ^ 2 - b) ^ 2 - ((2 * b * (U + 2 * a) / V) ^ 4 + 2 * a * (2 * b * (U + 2 * a) / V) ^ 2 + b ^ 2)) = - (4 * b ^ 2 * (U + 2 * a) ^ 3) * (V ^ 2 - (U ^ 3 + (2 * a) * U ^ 2 + (- 4 * b ^ 2) * U + (- 8 * a * b ^ 2))) := by
      field_simp [hV] <;> ring
    have h0 : (V ^ 4) * ((2 * b * U * (U + 2 * a) ^ 2 / V ^ 2 - b) ^ 2 - ((2 * b * (U + 2 * a) / V) ^ 4 + 2 * a * (2 * b * (U + 2 * a) / V) ^ 2 + b ^ 2)) = 0 := by
      rw [hId]
      linear_combination (- (4 * b ^ 2 * (U + 2 * a) ^ 3)) * hUV
    have h1 : (2 * b * U * (U + 2 * a) ^ 2 / V ^ 2 - b) ^ 2 - ((2 * b * (U + 2 * a) / V) ^ 4 + 2 * a * (2 * b * (U + 2 * a) / V) ^ 2 + b ^ 2) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero 4 hV)
      · exact h2
    linear_combination h1
  have hRecX : (4 * a * b + 2 * b * (2 * b * (y + b) / x ^ 2)) / (4 * b * (a * x ^ 2 + b * y + b ^ 2) / x ^ 3) = x := by
    field_simp [hx, hb, hyb, hFac] <;> ring
  have hRecY : (2 * b * (y + b) / x ^ 2) / (2 * b) * x ^ 2 - b = y := by
    field_simp [hx, hb] <;> ring
  have hXR : (2 * b * (U + 2 * a) / V) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hUa) hV
  have hFactV : V ^ 2 = (U + 2 * a) * (U - 2 * b) * (U + 2 * b) := by
    linear_combination hUV
  have hB2 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ = 8 * a := by
    show (0 ^ 2 + 4 * (2 * a)) = 8 * a
    ring
  have hB4 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ = - 8 * b ^ 2 := by
    show (2 * (- 4 * b ^ 2) + 0 * 0) = - 8 * b ^ 2
    ring
  have hB6 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₆ = - 32 * a * b ^ 2 := by
    show (0 ^ 2 + 4 * (- 8 * a * b ^ 2)) = - 32 * a * b ^ 2
    ring
  have hB8 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₈ = - 16 * b ^ 2 * (4 * a ^ 2 + b ^ 2) := by
    show (0 ^ 2 * (- 8 * a * b ^ 2) + 4 * (2 * a) * (- 8 * a * b ^ 2) - 0 * 0 * (- 4 * b ^ 2) + (2 * a) * 0 ^ 2 - (- 4 * b ^ 2) ^ 2) = - 16 * b ^ 2 * (4 * a ^ 2 + b ^ 2)
    ring
  have hC4 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₄ = 64 * (a ^ 2 + 3 * b ^ 2) := by
    have hrw : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₄ = (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ ^ 2 - 24 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ := rfl
    rw [hrw, hB2, hB4]
    ring
  have hC6 : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₆ = - 512 * a * (a ^ 2 - 9 * b ^ 2) := by
    have hrw : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).c₆ = - (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ ^ 3 + 36 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ - 216 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₆ := rfl
    rw [hrw, hB2, hB4, hB6]
    ring
  have hDelta : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).Δ = 4096 * b ^ 2 * (a - b) ^ 2 * (a + b) ^ 2 := by
    have hrw : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).Δ = - (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ ^ 2 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₈ - 8 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ ^ 3 - 27 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₆ ^ 2 + 9 * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₂ * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₄ * (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).b₆ := rfl
    rw [hrw, hB2, hB4, hB6, hB8]
    ring
  have hDeltaNe : (W (0, (2 * a), 0, (- 4 * b ^ 2), (- 8 * a * b ^ 2))).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) (pow_ne_zero 2 hab1)) (pow_ne_zero 2 hab2)
  have hNegX : y ^ 2 = (- x) ^ 4 + 2 * a * (- x) ^ 2 + b ^ 2 := by
    linear_combination hSrc
  exact ⟨hFwd, hFwdNeg, hNegX, by ring, hX, hY, hX2b, hXneg2b, hXneg2a, hRecX, hRecY, hConv, hXR, hUV, hFactV, hRoot, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaNe, habsq⟩
