import Mathlib

theorem Conjectures.CenterManuscripts.BergamotCostmaryValerian : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ D u v X Y : ℚ, D ≠ 0 → u ^ 3 + v ^ 3 = D → (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation X Y → ((W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * D / (u + v)) (36 * D * (u - v) / (u + v)) ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * D / (u + v)) (- (36 * D * (u - v) / (u + v))) ∧ u + v ≠ 0 ∧ (12 * D / (u + v)) ≠ 0 ∧ (36 * D + (36 * D * (u - v) / (u + v))) / (6 * (12 * D / (u + v))) = u ∧ (36 * D - (36 * D * (u - v) / (u + v))) / (6 * (12 * D / (u + v))) = v ∧ 12 * D / (12 * D / (u + v)) = u + v ∧ ((36 * D + Y) / (6 * X)) ^ 3 + ((36 * D - Y) / (6 * X)) ^ 3 = D ∧ (36 * D + Y) / (6 * X) + (36 * D - Y) / (6 * X) = 12 * D / X ∧ (36 * D + Y) / (6 * X) - (36 * D - Y) / (6 * X) = Y / (3 * X) ∧ X ≠ 0 ∧ Y ^ 2 = X ^ 3 - 432 * D ^ 2 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).b₂ = 0 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).b₄ = 0 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).b₆ = - 1728 * D ^ 2 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).b₈ = 0 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).c₄ = 0 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).c₆ = 373248 * D ^ 2 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).Δ = - 80621568 * D ^ 4 ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).Δ ≠ 0 ∧ (∀ t : ℚ, D = t ^ 3 → ((W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * t ^ 2) (36 * t ^ 3) ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * t ^ 2) (- (36 * t ^ 3)))) ∧ (u = v → ((36 * D * (u - v) / (u + v)) = 0 ∧ 2 * u ^ 3 = D)))) := by
  intro W D u v X Y hD hSum hM
  have hs : u + v ≠ 0 := by
    intro hs0
    apply hD
    linear_combination - hSum + (u ^ 2 - u * v + v ^ 2) * hs0
  have hXY : Y ^ 2 = X ^ 3 - 432 * D ^ 2 := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hX : X ≠ 0 := by
    intro hX0
    rw [hX0] at hXY
    nlinarith [sq_nonneg Y, sq_pos_of_ne_zero hD]
  have hFwd : (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * D / (u + v)) (36 * D * (u - v) / (u + v)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (36 * D * (u - v) / (u + v)) ^ 2 + 0 * (12 * D / (u + v)) * (36 * D * (u - v) / (u + v)) + 0 * (36 * D * (u - v) / (u + v)) = (12 * D / (u + v)) ^ 3 + 0 * (12 * D / (u + v)) ^ 2 + 0 * (12 * D / (u + v)) + (- 432 * D ^ 2)
    rw [← hSum]
    field_simp [hs] <;> ring
  have hFwdNeg : (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * D / (u + v)) (- (36 * D * (u - v) / (u + v))) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (36 * D * (u - v) / (u + v))) ^ 2 + 0 * (12 * D / (u + v)) * (- (36 * D * (u - v) / (u + v))) + 0 * (- (36 * D * (u - v) / (u + v))) = (12 * D / (u + v)) ^ 3 + 0 * (12 * D / (u + v)) ^ 2 + 0 * (12 * D / (u + v)) + (- 432 * D ^ 2)
    rw [← hSum]
    field_simp [hs] <;> ring
  have hXF : (12 * D / (u + v)) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hD) hs
  have hRecU : (36 * D + (36 * D * (u - v) / (u + v))) / (6 * (12 * D / (u + v))) = u := by
    field_simp [hs, hD] <;> ring
  have hRecV : (36 * D - (36 * D * (u - v) / (u + v))) / (6 * (12 * D / (u + v))) = v := by
    field_simp [hs, hD] <;> ring
  have hRecS : 12 * D / (12 * D / (u + v)) = u + v := by
    field_simp [hs, hD] <;> ring
  have hRev : ((36 * D + Y) / (6 * X)) ^ 3 + ((36 * D - Y) / (6 * X)) ^ 3 = D := by
    have hStep : ((36 * D + Y) / (6 * X)) ^ 3 + ((36 * D - Y) / (6 * X)) ^ 3 = D * (432 * D ^ 2 + Y ^ 2) / X ^ 3 := by
      field_simp [hX] <;> ring
    rw [hStep, hXY]
    field_simp [hX] <;> ring
  have hRevS : (36 * D + Y) / (6 * X) + (36 * D - Y) / (6 * X) = 12 * D / X := by
    field_simp [hX] <;> ring
  have hRevD : (36 * D + Y) / (6 * X) - (36 * D - Y) / (6 * X) = Y / (3 * X) := by
    field_simp [hX] <;> ring
  have hB2 : (W (0, 0, 0, 0, - 432 * D ^ 2)).b₂ = 0 := by
    show (0 ^ 2 + 4 * 0) = 0
    ring
  have hB4 : (W (0, 0, 0, 0, - 432 * D ^ 2)).b₄ = 0 := by
    show (2 * 0 + 0 * 0) = 0
    ring
  have hB6 : (W (0, 0, 0, 0, - 432 * D ^ 2)).b₆ = - 1728 * D ^ 2 := by
    show (0 ^ 2 + 4 * (- 432 * D ^ 2)) = - 1728 * D ^ 2
    ring
  have hB8 : (W (0, 0, 0, 0, - 432 * D ^ 2)).b₈ = 0 := by
    show (0 ^ 2 * (- 432 * D ^ 2) + 4 * 0 * (- 432 * D ^ 2) - 0 * 0 * 0 + 0 * 0 ^ 2 - 0 ^ 2) = 0
    ring
  have hC4 : (W (0, 0, 0, 0, - 432 * D ^ 2)).c₄ = 0 := by
    show (0 ^ 2 + 4 * 0) ^ 2 - 24 * (2 * 0 + 0 * 0) = 0
    ring
  have hC6 : (W (0, 0, 0, 0, - 432 * D ^ 2)).c₆ = 373248 * D ^ 2 := by
    show - (0 ^ 2 + 4 * 0) ^ 3 + 36 * (0 ^ 2 + 4 * 0) * (2 * 0 + 0 * 0) - 216 * (0 ^ 2 + 4 * (- 432 * D ^ 2)) = 373248 * D ^ 2
    ring
  have hDelta : (W (0, 0, 0, 0, - 432 * D ^ 2)).Δ = - 80621568 * D ^ 4 := by
    show - (0 ^ 2 + 4 * 0) ^ 2 * (0 ^ 2 * (- 432 * D ^ 2) + 4 * 0 * (- 432 * D ^ 2) - 0 * 0 * 0 + 0 * 0 ^ 2 - 0 ^ 2) - 8 * (2 * 0 + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * (- 432 * D ^ 2)) ^ 2 + 9 * (0 ^ 2 + 4 * 0) * (2 * 0 + 0 * 0) * (0 ^ 2 + 4 * (- 432 * D ^ 2)) = - 80621568 * D ^ 4
    ring
  have hDeltaNe : (W (0, 0, 0, 0, - 432 * D ^ 2)).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hD)
  have hCube : ∀ t : ℚ, D = t ^ 3 → ((W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * t ^ 2) (36 * t ^ 3) ∧ (W (0, 0, 0, 0, - 432 * D ^ 2)).toAffine.Equation (12 * t ^ 2) (- (36 * t ^ 3))) := by
    intro t ht
    constructor
    · rw [WeierstrassCurve.Affine.equation_iff]
      show (36 * t ^ 3) ^ 2 + 0 * (12 * t ^ 2) * (36 * t ^ 3) + 0 * (36 * t ^ 3) = (12 * t ^ 2) ^ 3 + 0 * (12 * t ^ 2) ^ 2 + 0 * (12 * t ^ 2) + (- 432 * D ^ 2)
      rw [ht]
      ring
    · rw [WeierstrassCurve.Affine.equation_iff]
      show (- (36 * t ^ 3)) ^ 2 + 0 * (12 * t ^ 2) * (- (36 * t ^ 3)) + 0 * (- (36 * t ^ 3)) = (12 * t ^ 2) ^ 3 + 0 * (12 * t ^ 2) ^ 2 + 0 * (12 * t ^ 2) + (- 432 * D ^ 2)
      rw [ht]
      ring
  have hEqUV : u = v → ((36 * D * (u - v) / (u + v)) = 0 ∧ 2 * u ^ 3 = D) := by
    intro huv
    constructor
    · have hdiff : u - v = 0 := by linear_combination huv
      rw [hdiff]
      ring
    · linear_combination hSum + (u ^ 2 + u * v + v ^ 2) * huv
  exact ⟨hFwd, hFwdNeg, hs, hXF, hRecU, hRecV, hRecS, hRev, hRevS, hRevD, hX, hXY, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaNe, hCube, hEqUV⟩
