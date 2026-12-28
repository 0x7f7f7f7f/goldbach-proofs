import Mathlib

theorem Conjectures.CenterManuscripts.CampionDockSorrel : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y : ℚ, y ^ 2 = x ^ 3 + a * x ^ 2 + b * x → ((W (0, a, 0, b, 0)).toAffine.Equation x y ∧ (W (0, a, 0, b, 0)).toAffine.Equation 0 0 ∧ (W (0, a, 0, b, 0)).toAffine.Equation x (- y) ∧ (W (0, a, 0, b, 0)).c₄ = 16 * (a ^ 2 - 3 * b) ∧ (W (0, a, 0, b, 0)).c₆ = 32 * a * (9 * b - 2 * a ^ 2) ∧ (W (0, a, 0, b, 0)).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) ∧ ((W (0, a, 0, b, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ a ^ 2 ≠ 4 * b)) ∧ (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation 0 0 ∧ (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).c₄ = 16 * (a ^ 2 + 12 * b) ∧ (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).c₆ = 64 * a * (36 * b - a ^ 2) ∧ (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).Δ = 256 * b * (a ^ 2 - 4 * b) ^ 2 ∧ ((W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ a ^ 2 ≠ 4 * b)) ∧ (x = 0 → y = 0) ∧ (y = 0 → (x = 0 ∨ x ^ 2 + a * x + b = 0)) ∧ (x ≠ 0 → (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation (x + a + b / x) (y * (b - x ^ 2) / x ^ 2)) ∧ (x ≠ 0 → (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation (x + a + b / x) (- (y * (b - x ^ 2) / x ^ 2))) ∧ ((x ≠ 0 ∧ y = 0) → (x + a + b / x) = 0))) := by
  intro W a b x y hM
  have hDom : (W (0, a, 0, b, 0)).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + a * x ^ 2 + b * x + 0
    linear_combination hM
  have hDom0 : (W (0, a, 0, b, 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + a * (0 : ℚ) ^ 2 + b * 0 + 0
    ring
  have hDomNeg : (W (0, a, 0, b, 0)).toAffine.Equation x (- y) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- y) ^ 2 + 0 * x * (- y) + 0 * (- y) = x ^ 3 + a * x ^ 2 + b * x + 0
    linear_combination hM
  have hC4 : (W (0, a, 0, b, 0)).c₄ = 16 * (a ^ 2 - 3 * b) := by
    show (0 ^ 2 + 4 * a) ^ 2 - 24 * (2 * b + 0 * 0) = 16 * (a ^ 2 - 3 * b)
    ring
  have hC6 : (W (0, a, 0, b, 0)).c₆ = 32 * a * (9 * b - 2 * a ^ 2) := by
    show - (0 ^ 2 + 4 * a) ^ 3 + 36 * (0 ^ 2 + 4 * a) * (2 * b + 0 * 0) - 216 * (0 ^ 2 + 4 * 0) = 32 * a * (9 * b - 2 * a ^ 2)
    ring
  have hDelta : (W (0, a, 0, b, 0)).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
    show - (0 ^ 2 + 4 * a) ^ 2 * (0 ^ 2 * 0 + 4 * a * 0 - 0 * 0 * b + a * 0 ^ 2 - b ^ 2) - 8 * (2 * b + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 + 9 * (0 ^ 2 + 4 * a) * (2 * b + 0 * 0) * (0 ^ 2 + 4 * 0) = 16 * b ^ 2 * (a ^ 2 - 4 * b)
    ring
  have hDeltaIff : (W (0, a, 0, b, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ a ^ 2 ≠ 4 * b) := by
    rw [hDelta]
    constructor
    · intro h
      constructor
      · intro hb
        apply h
        rw [hb]
        ring
      · intro h4
        apply h
        have h5 : a ^ 2 - 4 * b = 0 := by linear_combination h4
        rw [h5]
        ring
    · intro h
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h.1)) (sub_ne_zero.mpr h.2)
  have hCod0 : (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + (- (2 * a)) * (0 : ℚ) ^ 2 + (a ^ 2 - 4 * b) * 0 + 0
    ring
  have hCC4 : (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).c₄ = 16 * (a ^ 2 + 12 * b) := by
    show (0 ^ 2 + 4 * (- (2 * a))) ^ 2 - 24 * (2 * (a ^ 2 - 4 * b) + 0 * 0) = 16 * (a ^ 2 + 12 * b)
    ring
  have hCC6 : (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).c₆ = 64 * a * (36 * b - a ^ 2) := by
    show - (0 ^ 2 + 4 * (- (2 * a))) ^ 3 + 36 * (0 ^ 2 + 4 * (- (2 * a))) * (2 * (a ^ 2 - 4 * b) + 0 * 0) - 216 * (0 ^ 2 + 4 * 0) = 64 * a * (36 * b - a ^ 2)
    ring
  have hCDelta : (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).Δ = 256 * b * (a ^ 2 - 4 * b) ^ 2 := by
    show - (0 ^ 2 + 4 * (- (2 * a))) ^ 2 * (0 ^ 2 * 0 + 4 * (- (2 * a)) * 0 - 0 * 0 * (a ^ 2 - 4 * b) + (- (2 * a)) * 0 ^ 2 - (a ^ 2 - 4 * b) ^ 2) - 8 * (2 * (a ^ 2 - 4 * b) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 + 9 * (0 ^ 2 + 4 * (- (2 * a))) * (2 * (a ^ 2 - 4 * b) + 0 * 0) * (0 ^ 2 + 4 * 0) = 256 * b * (a ^ 2 - 4 * b) ^ 2
    ring
  have hCDeltaIff : (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).Δ ≠ 0 ↔ (b ≠ 0 ∧ a ^ 2 ≠ 4 * b) := by
    rw [hCDelta]
    constructor
    · intro h
      constructor
      · intro hb
        apply h
        rw [hb]
        ring
      · intro h4
        apply h
        have h5 : a ^ 2 - 4 * b = 0 := by linear_combination h4
        rw [h5]
        ring
    · intro h
      exact mul_ne_zero (mul_ne_zero (by norm_num) h.1) (pow_ne_zero 2 (sub_ne_zero.mpr h.2))
  have hX0 : x = 0 → y = 0 := by
    intro hx
    subst hx
    have h1 : y ^ 2 = 0 := by linear_combination hM
    exact (pow_eq_zero_iff (by norm_num)).mp h1
  have hY0 : y = 0 → (x = 0 ∨ x ^ 2 + a * x + b = 0) := by
    intro hy
    subst hy
    have h1 : x * (x ^ 2 + a * x + b) = 0 := by linear_combination - hM
    exact mul_eq_zero.mp h1
  have hMap : x ≠ 0 → (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation (x + a + b / x) (y * (b - x ^ 2) / x ^ 2) := by
    intro hx
    rw [WeierstrassCurve.Affine.equation_iff]
    show (y * (b - x ^ 2) / x ^ 2) ^ 2 + 0 * (x + a + b / x) * (y * (b - x ^ 2) / x ^ 2) + 0 * (y * (b - x ^ 2) / x ^ 2) = (x + a + b / x) ^ 3 + (- (2 * a)) * (x + a + b / x) ^ 2 + (a ^ 2 - 4 * b) * (x + a + b / x) + 0
    field_simp
    linear_combination (b - x ^ 2) ^ 2 * hM
  have hMapNeg : x ≠ 0 → (W (0, - (2 * a), 0, a ^ 2 - 4 * b, 0)).toAffine.Equation (x + a + b / x) (- (y * (b - x ^ 2) / x ^ 2)) := by
    intro hx
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (y * (b - x ^ 2) / x ^ 2)) ^ 2 + 0 * (x + a + b / x) * (- (y * (b - x ^ 2) / x ^ 2)) + 0 * (- (y * (b - x ^ 2) / x ^ 2)) = (x + a + b / x) ^ 3 + (- (2 * a)) * (x + a + b / x) ^ 2 + (a ^ 2 - 4 * b) * (x + a + b / x) + 0
    field_simp
    linear_combination (b - x ^ 2) ^ 2 * hM
  have hTors : (x ≠ 0 ∧ y = 0) → (x + a + b / x) = 0 := by
    intro h
    rcases hY0 h.2 with hx0 | hquad
    · exact absurd hx0 h.1
    · have hx : x ≠ 0 := h.1
      have hMul : (x + a + b / x) * x = x ^ 2 + a * x + b := by
        field_simp
      rw [hquad] at hMul
      rcases mul_eq_zero.mp hMul with hX | hx0
      · exact hX
      · exact absurd hx0 hx
  exact ⟨hDom, hDom0, hDomNeg, hC4, hC6, hDelta, hDeltaIff, hCod0, hCC4, hCC6, hCDelta, hCDeltaIff, hX0, hY0, hMap, hMapNeg, hTors⟩
