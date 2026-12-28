import Mathlib

theorem Conjectures.CenterManuscripts.MoonwortDropwortHartwort : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y U V : ℚ, a ≠ 0 → b ≠ 0 → a - b ≠ 0 → a + b ≠ 0 → x ≠ 0 → a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1) → (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation U V → U ≠ 0 → V ≠ 0 → ((W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation (a * (a * x - b * y) / x) (a * b * (a * x - b * y) / x ^ 2) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation (a * (a * x - b * y) / x) (- (a * b * (a * x - b * y) / x ^ 2)) ∧ a * (- x) * ((- y) ^ 2 - 1) = b * (- y) * ((- x) ^ 2 - 1) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation 0 0 ∧ a * (1 : ℚ) * ((1 : ℚ) ^ 2 - 1) = b * (1 : ℚ) * ((1 : ℚ) ^ 2 - 1) ∧ (a * (a * x - b * y) / x) ≠ 0 ∧ (a * b * (a * x - b * y) / x ^ 2) ≠ 0 ∧ y ≠ 0 ∧ (a * (a * x - b * y) / x) ≠ a ^ 2 ∧ (a * (a * x - b * y) / x) ≠ a ^ 2 - b ^ 2 ∧ b * (a * (a * x - b * y) / x) / (a * b * (a * x - b * y) / x ^ 2) = x ∧ (a * (a * x - b * y) / x) * (a ^ 2 - (a * (a * x - b * y) / x)) / (a * (a * b * (a * x - b * y) / x ^ 2)) = y ∧ a * (b * U / V) * ((U * (a ^ 2 - U) / (a * V)) ^ 2 - 1) = b * (U * (a ^ 2 - U) / (a * V)) * ((b * U / V) ^ 2 - 1) ∧ (b * U / V) ≠ 0 ∧ V ^ 2 = U ^ 3 + (b ^ 2 - 2 * a ^ 2) * U ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * U ∧ V ^ 2 = U * (U - a ^ 2) * (U - a ^ 2 + b ^ 2) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ = 4 * b ^ 2 - 8 * a ^ 2 ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ = 2 * a ^ 2 * (a ^ 2 - b ^ 2) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₆ = 0 ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₈ = - a ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₄ = 16 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₆ = 32 * (b ^ 2 - 2 * a ^ 2) * (a ^ 4 - a ^ 2 * b ^ 2 - 2 * b ^ 4) ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).Δ = 16 * a ^ 4 * b ^ 4 * (a - b) ^ 2 * (a + b) ^ 2 ∧ (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).Δ ≠ 0 ∧ a ^ 2 - b ^ 2 ≠ 0)) := by
  intro W a b x y U V ha hb hab1 hab2 hx hSrc hM hU hV
  have habsq : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h
    have h0 : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hab1 h1
    · exact hab2 h1
  have hy : y ≠ 0 := by
    intro h
    rw [h] at hSrc
    have h0 : a * x = 0 := by linear_combination - hSrc
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact ha h1
    · exact hx h1
  have hne : a * x - b * y ≠ 0 := by
    intro h
    have h0 : a * x ^ 3 * (a - b) * (a + b) = 0 := by
      linear_combination b ^ 2 * hSrc + (a ^ 2 * x ^ 2 + a * b * x * y - b ^ 2 * x ^ 2 + b ^ 2) * h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact ha h3
        · exact absurd h3 (pow_ne_zero 3 hx)
      · exact hab1 h2
    · exact hab2 h1
  have hne2 : b * x - a * y ≠ 0 := by
    intro h
    have h0 : x * (a - b) * (a + b) = 0 := by
      linear_combination - a * hSrc - (a * x * y + b) * h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hx h2
      · exact hab1 h2
    · exact hab2 h1
  have hX : (a * (a * x - b * y) / x) ≠ 0 := div_ne_zero (mul_ne_zero ha hne) hx
  have hY : (a * b * (a * x - b * y) / x ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hne) (pow_ne_zero 2 hx)
  have hXa : (a * (a * x - b * y) / x) ≠ a ^ 2 := by
    intro h
    have hId : x * ((a * (a * x - b * y) / x) - a ^ 2) = - (a * b * y) := by
      field_simp [hx]
      ring
    rw [h] at hId
    have h0 : a * b * y = 0 := by linear_combination hId
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact ha h2
      · exact hb h2
    · exact hy h1
  have hXb : (a * (a * x - b * y) / x) ≠ a ^ 2 - b ^ 2 := by
    intro h
    have hId : x * ((a * (a * x - b * y) / x) - (a ^ 2 - b ^ 2)) = b * (b * x - a * y) := by
      field_simp [hx]
      ring
    rw [h] at hId
    have h0 : b * (b * x - a * y) = 0 := by linear_combination - hId
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hb h1
    · exact hne2 h1
  have hKey : (a * b * (a * x - b * y) / x ^ 2) ^ 2 = (a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x) := by
    have hId : (x ^ 4) * ((a * b * (a * x - b * y) / x ^ 2) ^ 2 - ((a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x))) = - (a ^ 2 * b ^ 2 * (a * x - b * y)) * (a * x * (y ^ 2 - 1) - b * y * (x ^ 2 - 1)) := by
      field_simp [hx]
      ring
    have h0 : (x ^ 4) * ((a * b * (a * x - b * y) / x ^ 2) ^ 2 - ((a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x))) = 0 := by
      rw [hId]
      linear_combination (- (a ^ 2 * b ^ 2 * (a * x - b * y))) * hSrc
    have h1 : (a * b * (a * x - b * y) / x ^ 2) ^ 2 - ((a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x)) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero 4 hx)
      · exact h2
    linear_combination h1
  have hFwd : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation (a * (a * x - b * y) / x) (a * b * (a * x - b * y) / x ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (a * b * (a * x - b * y) / x ^ 2) ^ 2 + 0 * (a * (a * x - b * y) / x) * (a * b * (a * x - b * y) / x ^ 2) + 0 * (a * b * (a * x - b * y) / x ^ 2) = (a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x) + 0
    linear_combination hKey
  have hFwdNeg : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation (a * (a * x - b * y) / x) (- (a * b * (a * x - b * y) / x ^ 2)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (a * b * (a * x - b * y) / x ^ 2)) ^ 2 + 0 * (a * (a * x - b * y) / x) * (- (a * b * (a * x - b * y) / x ^ 2)) + 0 * (- (a * b * (a * x - b * y) / x ^ 2)) = (a * (a * x - b * y) / x) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (a * (a * x - b * y) / x) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (a * (a * x - b * y) / x) + 0
    linear_combination hKey
  have hPt0 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * (0 : ℚ) * (0 : ℚ) + 0 * (0 : ℚ) = (0 : ℚ) ^ 3 + (b ^ 2 - 2 * a ^ 2) * (0 : ℚ) ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * (0 : ℚ) + 0
    ring
  have hUV : V ^ 2 = U ^ 3 + (b ^ 2 - 2 * a ^ 2) * U ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * U := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hConv : a * (b * U / V) * ((U * (a ^ 2 - U) / (a * V)) ^ 2 - 1) = b * (U * (a ^ 2 - U) / (a * V)) * ((b * U / V) ^ 2 - 1) := by
    have hId : (a * V ^ 3) * (a * (b * U / V) * ((U * (a ^ 2 - U) / (a * V)) ^ 2 - 1) - b * (U * (a ^ 2 - U) / (a * V)) * ((b * U / V) ^ 2 - 1)) = - (b * U ^ 2) * (V ^ 2 - (U ^ 3 + (b ^ 2 - 2 * a ^ 2) * U ^ 2 + (a ^ 2 * (a ^ 2 - b ^ 2)) * U)) := by
      field_simp [ha, hV]
      ring
    have h0 : (a * V ^ 3) * (a * (b * U / V) * ((U * (a ^ 2 - U) / (a * V)) ^ 2 - 1) - b * (U * (a ^ 2 - U) / (a * V)) * ((b * U / V) ^ 2 - 1)) = 0 := by
      rw [hId]
      linear_combination (- (b * U ^ 2)) * hUV
    have h1 : a * (b * U / V) * ((U * (a ^ 2 - U) / (a * V)) ^ 2 - 1) - b * (U * (a ^ 2 - U) / (a * V)) * ((b * U / V) ^ 2 - 1) = 0 := by
      rcases mul_eq_zero.mp h0 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 ha
        · exact absurd h3 (pow_ne_zero 3 hV)
      · exact h2
    linear_combination h1
  have hRecX : b * (a * (a * x - b * y) / x) / (a * b * (a * x - b * y) / x ^ 2) = x := by
    field_simp [hx, ha, hb, hne]
  have hRecY : (a * (a * x - b * y) / x) * (a ^ 2 - (a * (a * x - b * y) / x)) / (a * (a * b * (a * x - b * y) / x ^ 2)) = y := by
    field_simp [hx, ha, hb, hne]
    ring
  have hXR : (b * U / V) ≠ 0 := div_ne_zero (mul_ne_zero hb hU) hV
  have hFactV : V ^ 2 = U * (U - a ^ 2) * (U - a ^ 2 + b ^ 2) := by
    linear_combination hUV
  have hB2 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ = 4 * b ^ 2 - 8 * a ^ 2 := by
    show (0 ^ 2 + 4 * (b ^ 2 - 2 * a ^ 2)) = 4 * b ^ 2 - 8 * a ^ 2
    ring
  have hB4 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ = 2 * a ^ 2 * (a ^ 2 - b ^ 2) := by
    show (2 * (a ^ 2 * (a ^ 2 - b ^ 2)) + 0 * 0) = 2 * a ^ 2 * (a ^ 2 - b ^ 2)
    ring
  have hB6 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₆ = 0 := by
    show (0 ^ 2 + 4 * 0) = 0
    ring
  have hB8 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₈ = - a ^ 4 * (a ^ 2 - b ^ 2) ^ 2 := by
    show (0 ^ 2 * 0 + 4 * (b ^ 2 - 2 * a ^ 2) * 0 - 0 * 0 * (a ^ 2 * (a ^ 2 - b ^ 2)) + (b ^ 2 - 2 * a ^ 2) * 0 ^ 2 - (a ^ 2 * (a ^ 2 - b ^ 2)) ^ 2) = - a ^ 4 * (a ^ 2 - b ^ 2) ^ 2
    ring
  have hC4 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₄ = 16 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
    have hrw : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₄ = (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ ^ 2 - 24 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ := rfl
    rw [hrw, hB2, hB4]
    ring
  have hC6 : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₆ = 32 * (b ^ 2 - 2 * a ^ 2) * (a ^ 4 - a ^ 2 * b ^ 2 - 2 * b ^ 4) := by
    have hrw : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).c₆ = - (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ ^ 3 + 36 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ - 216 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₆ := rfl
    rw [hrw, hB2, hB4, hB6]
    ring
  have hDelta : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).Δ = 16 * a ^ 4 * b ^ 4 * (a - b) ^ 2 * (a + b) ^ 2 := by
    have hrw : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).Δ = - (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ ^ 2 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₈ - 8 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ ^ 3 - 27 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₆ ^ 2 + 9 * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₂ * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₄ * (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).b₆ := rfl
    rw [hrw, hB2, hB4, hB6, hB8]
    ring
  have hDeltaNe : (W (0, (b ^ 2 - 2 * a ^ 2), 0, (a ^ 2 * (a ^ 2 - b ^ 2)), 0)).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha)) (pow_ne_zero 4 hb)) (pow_ne_zero 2 hab1)) (pow_ne_zero 2 hab2)
  have hNeg : a * (- x) * ((- y) ^ 2 - 1) = b * (- y) * ((- x) ^ 2 - 1) := by
    linear_combination - hSrc
  exact ⟨hFwd, hFwdNeg, hNeg, hPt0, by ring, hX, hY, hy, hXa, hXb, hRecX, hRecY, hConv, hXR, hUV, hFactV, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaNe, habsq⟩
