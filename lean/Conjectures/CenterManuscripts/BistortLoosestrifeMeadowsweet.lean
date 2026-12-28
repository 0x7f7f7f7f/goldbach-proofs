import Mathlib

theorem Conjectures.CenterManuscripts.BistortLoosestrifeMeadowsweet : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ d a b x y : ℚ, d ≠ 0 → d * y ^ 2 = x ^ 3 + a * x + b → ((W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation (d * x) (d ^ 2 * y) ∧ (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation (d * x) (- (d ^ 2 * y)) ∧ (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ = - 48 * (d ^ 2 * a) ∧ (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₆ = - 864 * (d ^ 3 * b) ∧ (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ = d ^ 6 * (- 16 * (4 * a ^ 3 + 27 * b ^ 2)) ∧ ((W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ ≠ 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) ∧ ((W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ = 0 ↔ a = 0) ∧ ((W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₆ = 0 ↔ b = 0) ∧ (∀ X Y : ℚ, (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation X Y → d * (Y / d ^ 2) ^ 2 = (X / d) ^ 3 + a * (X / d) + b) ∧ (∀ t : ℚ, d = t ^ 2 → (W (0, 0, 0, a, b)).toAffine.Equation x (t * y)) ∧ (y = 0 → x ^ 3 + a * x + b = 0) ∧ (x = 0 → (d ^ 2 * y) ^ 2 = d ^ 3 * b) ∧ ((W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ ≠ 0 → (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ ^ 3 / (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ = (- 48 * a) ^ 3 / (- 16 * (4 * a ^ 3 + 27 * b ^ 2))))) := by
  intro W d a b x y hd hM
  have hMap : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation (d * x) (d ^ 2 * y) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (d ^ 2 * y) ^ 2 + 0 * (d * x) * (d ^ 2 * y) + 0 * (d ^ 2 * y) = (d * x) ^ 3 + 0 * (d * x) ^ 2 + (d ^ 2 * a) * (d * x) + d ^ 3 * b
    linear_combination d ^ 3 * hM
  have hMapNeg : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation (d * x) (- (d ^ 2 * y)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (d ^ 2 * y)) ^ 2 + 0 * (d * x) * (- (d ^ 2 * y)) + 0 * (- (d ^ 2 * y)) = (d * x) ^ 3 + 0 * (d * x) ^ 2 + (d ^ 2 * a) * (d * x) + d ^ 3 * b
    linear_combination d ^ 3 * hM
  have hC4 : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ = - 48 * (d ^ 2 * a) := by
    show (0 ^ 2 + 4 * 0) ^ 2 - 24 * (2 * (d ^ 2 * a) + 0 * 0) = - 48 * (d ^ 2 * a)
    ring
  have hC6 : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₆ = - 864 * (d ^ 3 * b) := by
    show - (0 ^ 2 + 4 * 0) ^ 3 + 36 * (0 ^ 2 + 4 * 0) * (2 * (d ^ 2 * a) + 0 * 0) - 216 * (0 ^ 2 + 4 * (d ^ 3 * b)) = - 864 * (d ^ 3 * b)
    ring
  have hDelta : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ = d ^ 6 * (- 16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
    show - (0 ^ 2 + 4 * 0) ^ 2 * (0 ^ 2 * (d ^ 3 * b) + 4 * 0 * (d ^ 3 * b) - 0 * 0 * (d ^ 2 * a) + 0 * 0 ^ 2 - (d ^ 2 * a) ^ 2) - 8 * (2 * (d ^ 2 * a) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * (d ^ 3 * b)) ^ 2 + 9 * (0 ^ 2 + 4 * 0) * (2 * (d ^ 2 * a) + 0 * 0) * (0 ^ 2 + 4 * (d ^ 3 * b)) = d ^ 6 * (- 16 * (4 * a ^ 3 + 27 * b ^ 2))
    ring
  have hDeltaIff : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ ≠ 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    rw [hDelta]
    constructor
    · intro h h4
      apply h
      rw [h4]
      ring
    · intro h
      exact mul_ne_zero (pow_ne_zero 6 hd) (mul_ne_zero (by norm_num) h)
  have hC4Iff : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ = 0 ↔ a = 0 := by
    rw [hC4]
    constructor
    · intro h
      have h1 : d ^ 2 * a = 0 := by linear_combination - h / 48
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd ((pow_eq_zero_iff (by norm_num)).mp h2) hd
      · exact h2
    · intro h
      rw [h]
      ring
  have hC6Iff : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₆ = 0 ↔ b = 0 := by
    rw [hC6]
    constructor
    · intro h
      have h1 : d ^ 3 * b = 0 := by linear_combination - h / 864
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd ((pow_eq_zero_iff (by norm_num)).mp h2) hd
      · exact h2
    · intro h
      rw [h]
      ring
  have hBack : ∀ X Y : ℚ, (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).toAffine.Equation X Y → d * (Y / d ^ 2) ^ 2 = (X / d) ^ 3 + a * (X / d) + b := by
    intro X Y hXY
    rw [WeierstrassCurve.Affine.equation_iff] at hXY
    have h2 : Y ^ 2 = X ^ 3 + (d ^ 2 * a) * X + d ^ 3 * b := by
      linear_combination hXY
    have hL : d * (Y / d ^ 2) ^ 2 = Y ^ 2 / d ^ 3 := by
      field_simp <;> ring
    have hR : (X / d) ^ 3 + a * (X / d) + b = (X ^ 3 + (d ^ 2 * a) * X + d ^ 3 * b) / d ^ 3 := by
      field_simp <;> ring
    rw [hL, hR, h2]
  have hSquare : ∀ t : ℚ, d = t ^ 2 → (W (0, 0, 0, a, b)).toAffine.Equation x (t * y) := by
    intro t ht
    rw [WeierstrassCurve.Affine.equation_iff]
    show (t * y) ^ 2 + 0 * x * (t * y) + 0 * (t * y) = x ^ 3 + 0 * x ^ 2 + a * x + b
    rw [ht] at hM
    linear_combination hM
  have hY0 : y = 0 → x ^ 3 + a * x + b = 0 := by
    intro hy
    rw [hy] at hM
    linear_combination - hM
  have hX0 : x = 0 → (d ^ 2 * y) ^ 2 = d ^ 3 * b := by
    intro hx
    rw [hx] at hM
    linear_combination d ^ 3 * hM
  have hRatio : (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ ≠ 0 → (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).c₄ ^ 3 / (W (0, 0, 0, d ^ 2 * a, d ^ 3 * b)).Δ = (- 48 * a) ^ 3 / (- 16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
    intro hD
    have h4 : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := hDeltaIff.mp hD
    rw [hC4, hDelta]
    field_simp <;> ring
  exact ⟨hMap, hMapNeg, hC4, hC6, hDelta, hDeltaIff, hC4Iff, hC6Iff, hBack, hSquare, hY0, hX0, hRatio⟩
