import Mathlib

theorem Conjectures.CenterManuscripts.GermanderEyebrightMilkwort : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ D a b c X Y : ℚ, D ≠ 0 → a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * D → b ≠ 0 → (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation X Y → Y ≠ 0 → ((W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (a + c) / b) (2 * D ^ 2 * (a + c) / b ^ 2) ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (a + c) / b) (- (2 * D ^ 2 * (a + c) / b ^ 2)) ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (b + c) / a) (2 * D ^ 2 * (b + c) / a ^ 2) ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (b + c) / a) (- (2 * D ^ 2 * (b + c) / a ^ 2)) ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation 0 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation D 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (- D) 0 ∧ a ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0 ∧ (2 * D ^ 2 * (a + c) / b ^ 2) ≠ 0 ∧ 2 * D * (D * (a + c) / b) / (2 * D ^ 2 * (a + c) / b ^ 2) = b ∧ ((D * (a + c) / b) ^ 2 - D ^ 2) / (2 * D ^ 2 * (a + c) / b ^ 2) = a ∧ ((D * (a + c) / b) ^ 2 + D ^ 2) / (2 * D ^ 2 * (a + c) / b ^ 2) = c ∧ (a + c) * (c - a) = b ^ 2 ∧ (2 * D * X / Y) ^ 2 + ((X ^ 2 - D ^ 2) / Y) ^ 2 = ((X ^ 2 + D ^ 2) / Y) ^ 2 ∧ (2 * D * X / Y) * ((X ^ 2 - D ^ 2) / Y) = 2 * D ∧ X ≠ 0 ∧ X ^ 2 - D ^ 2 ≠ 0 ∧ X ≠ D ∧ X ≠ - D ∧ Y ^ 2 = X ^ 3 - D ^ 2 * X ∧ (W (0, 0, 0, - D ^ 2, 0)).b₂ = 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).b₄ = - 2 * D ^ 2 ∧ (W (0, 0, 0, - D ^ 2, 0)).b₆ = 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).b₈ = - D ^ 4 ∧ (W (0, 0, 0, - D ^ 2, 0)).c₄ = 48 * D ^ 2 ∧ (W (0, 0, 0, - D ^ 2, 0)).c₆ = 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).Δ = 64 * D ^ 6 ∧ (W (0, 0, 0, - D ^ 2, 0)).Δ ≠ 0 ∧ (W (0, 0, 0, - D ^ 2, 0)).c₄ ^ 3 / (W (0, 0, 0, - D ^ 2, 0)).Δ = 1728 ∧ (a = b → (c ^ 2 = 2 * a ^ 2 ∧ 2 * D = a ^ 2)))) := by
  intro W D a b c X Y hD hTri hArea hb hM hY
  have ha : a ≠ 0 := by
    intro ha0
    apply hD
    have h1 : a * b = 0 := by rw [ha0]; ring
    linear_combination - hArea / 2 + h1 / 2
  have hac : a + c ≠ 0 := by
    intro hac0
    apply hb
    have hb2 : b ^ 2 = 0 := by linear_combination hTri - (a - c) * hac0
    exact pow_eq_zero_iff (by norm_num) |>.mp hb2
  have hbc : b + c ≠ 0 := by
    intro hbc0
    apply ha
    have ha2 : a ^ 2 = 0 := by linear_combination hTri - (b - c) * hbc0
    exact pow_eq_zero_iff (by norm_num) |>.mp ha2
  have hXY : Y ^ 2 = X ^ 3 - D ^ 2 * X := by
    have h2 := hM
    rw [WeierstrassCurve.Affine.equation_iff] at h2
    linear_combination h2
  have hX : X ≠ 0 := by
    intro hX0
    apply hY
    have hy2 : Y ^ 2 = 0 := by rw [hXY, hX0]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp hy2
  have hXm : X ^ 2 - D ^ 2 ≠ 0 := by
    intro hm0
    apply hY
    have hy2 : Y ^ 2 = 0 := by
      have h3 : X ^ 3 - D ^ 2 * X = X * (X ^ 2 - D ^ 2) := by ring
      rw [hXY, h3, hm0]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp hy2
  have hXD : X ≠ D := by
    intro hXD0
    apply hY
    have hy2 : Y ^ 2 = 0 := by rw [hXY, hXD0]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp hy2
  have hXnD : X ≠ - D := by
    intro hXnD0
    apply hY
    have hy2 : Y ^ 2 = 0 := by rw [hXY, hXnD0]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp hy2
  have hYF : (2 * D ^ 2 * (a + c) / b ^ 2) ≠ 0 := by
    apply div_ne_zero _ (pow_ne_zero 2 hb)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD)) hac
  have h1 : (D * (a + c) / b) ^ 2 - D ^ 2 = a * (2 * D ^ 2 * (a + c) / b ^ 2) := by
    field_simp [hb]
    linear_combination - hTri
  have h2 : a * (D * (a + c) / b) = (2 * D ^ 2 * (a + c) / b ^ 2) := by
    field_simp [hb]
    linear_combination hArea
  have hKey : (2 * D ^ 2 * (a + c) / b ^ 2) ^ 2 = (D * (a + c) / b) ^ 3 - D ^ 2 * (D * (a + c) / b) := by
    linear_combination - (D * (a + c) / b) * h1 - (2 * D ^ 2 * (a + c) / b ^ 2) * h2
  have hFwd : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (a + c) / b) (2 * D ^ 2 * (a + c) / b ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (2 * D ^ 2 * (a + c) / b ^ 2) ^ 2 + 0 * (D * (a + c) / b) * (2 * D ^ 2 * (a + c) / b ^ 2) + 0 * (2 * D ^ 2 * (a + c) / b ^ 2) = (D * (a + c) / b) ^ 3 + 0 * (D * (a + c) / b) ^ 2 + (- D ^ 2) * (D * (a + c) / b) + 0
    linear_combination hKey
  have hFwdNeg : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (a + c) / b) (- (2 * D ^ 2 * (a + c) / b ^ 2)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (2 * D ^ 2 * (a + c) / b ^ 2)) ^ 2 + 0 * (D * (a + c) / b) * (- (2 * D ^ 2 * (a + c) / b ^ 2)) + 0 * (- (2 * D ^ 2 * (a + c) / b ^ 2)) = (D * (a + c) / b) ^ 3 + 0 * (D * (a + c) / b) ^ 2 + (- D ^ 2) * (D * (a + c) / b) + 0
    linear_combination hKey
  have h1s : (D * (b + c) / a) ^ 2 - D ^ 2 = b * (2 * D ^ 2 * (b + c) / a ^ 2) := by
    field_simp [ha]
    linear_combination - hTri
  have h2s : b * (D * (b + c) / a) = (2 * D ^ 2 * (b + c) / a ^ 2) := by
    field_simp [ha]
    linear_combination hArea
  have hKeyS : (2 * D ^ 2 * (b + c) / a ^ 2) ^ 2 = (D * (b + c) / a) ^ 3 - D ^ 2 * (D * (b + c) / a) := by
    linear_combination - (D * (b + c) / a) * h1s - (2 * D ^ 2 * (b + c) / a ^ 2) * h2s
  have hSwap : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (b + c) / a) (2 * D ^ 2 * (b + c) / a ^ 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (2 * D ^ 2 * (b + c) / a ^ 2) ^ 2 + 0 * (D * (b + c) / a) * (2 * D ^ 2 * (b + c) / a ^ 2) + 0 * (2 * D ^ 2 * (b + c) / a ^ 2) = (D * (b + c) / a) ^ 3 + 0 * (D * (b + c) / a) ^ 2 + (- D ^ 2) * (D * (b + c) / a) + 0
    linear_combination hKeyS
  have hSwapNeg : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (D * (b + c) / a) (- (2 * D ^ 2 * (b + c) / a ^ 2)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (- (2 * D ^ 2 * (b + c) / a ^ 2)) ^ 2 + 0 * (D * (b + c) / a) * (- (2 * D ^ 2 * (b + c) / a ^ 2)) + 0 * (- (2 * D ^ 2 * (b + c) / a ^ 2)) = (D * (b + c) / a) ^ 3 + 0 * (D * (b + c) / a) ^ 2 + (- D ^ 2) * (D * (b + c) / a) + 0
    linear_combination hKeyS
  have hPt0 : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * 0 * 0 + 0 * 0 = (0 : ℚ) ^ 3 + 0 * (0 : ℚ) ^ 2 + (- D ^ 2) * 0 + 0
    ring
  have hPtD : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation D 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * D * 0 + 0 * 0 = D ^ 3 + 0 * D ^ 2 + (- D ^ 2) * D + 0
    ring
  have hPtND : (W (0, 0, 0, - D ^ 2, 0)).toAffine.Equation (- D) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℚ) ^ 2 + 0 * (- D) * 0 + 0 * 0 = (- D) ^ 3 + 0 * (- D) ^ 2 + (- D ^ 2) * (- D) + 0
    ring
  have hRecB : 2 * D * (D * (a + c) / b) / (2 * D ^ 2 * (a + c) / b ^ 2) = b := by
    field_simp [hb, hac, hD]
  have hRecA : ((D * (a + c) / b) ^ 2 - D ^ 2) / (2 * D ^ 2 * (a + c) / b ^ 2) = a := by
    rw [h1]
    field_simp [hYF]
  have hPlus : (D * (a + c) / b) ^ 2 + D ^ 2 = c * (2 * D ^ 2 * (a + c) / b ^ 2) := by
    field_simp [hb]
    linear_combination hTri
  have hRecC : ((D * (a + c) / b) ^ 2 + D ^ 2) / (2 * D ^ 2 * (a + c) / b ^ 2) = c := by
    rw [hPlus]
    field_simp [hYF]
  have hFact : (a + c) * (c - a) = b ^ 2 := by linear_combination - hTri
  have hRevTri : (2 * D * X / Y) ^ 2 + ((X ^ 2 - D ^ 2) / Y) ^ 2 = ((X ^ 2 + D ^ 2) / Y) ^ 2 := by
    field_simp [hY]
    ring
  have hRevArea : (2 * D * X / Y) * ((X ^ 2 - D ^ 2) / Y) = 2 * D := by
    field_simp [hY]
    linear_combination - hXY
  have hB2 : (W (0, 0, 0, - D ^ 2, 0)).b₂ = 0 := by
    show (0 ^ 2 + 4 * 0) = 0
    ring
  have hB4 : (W (0, 0, 0, - D ^ 2, 0)).b₄ = - 2 * D ^ 2 := by
    show (2 * (- D ^ 2) + 0 * 0) = - 2 * D ^ 2
    ring
  have hB6 : (W (0, 0, 0, - D ^ 2, 0)).b₆ = 0 := by
    show (0 ^ 2 + 4 * 0) = 0
    ring
  have hB8 : (W (0, 0, 0, - D ^ 2, 0)).b₈ = - D ^ 4 := by
    show (0 ^ 2 * 0 + 4 * 0 * 0 - 0 * 0 * (- D ^ 2) + 0 * 0 ^ 2 - (- D ^ 2) ^ 2) = - D ^ 4
    ring
  have hC4 : (W (0, 0, 0, - D ^ 2, 0)).c₄ = 48 * D ^ 2 := by
    show (0 ^ 2 + 4 * 0) ^ 2 - 24 * (2 * (- D ^ 2) + 0 * 0) = 48 * D ^ 2
    ring
  have hC6 : (W (0, 0, 0, - D ^ 2, 0)).c₆ = 0 := by
    show - (0 ^ 2 + 4 * 0) ^ 3 + 36 * (0 ^ 2 + 4 * 0) * (2 * (- D ^ 2) + 0 * 0) - 216 * (0 ^ 2 + 4 * 0) = 0
    ring
  have hDelta : (W (0, 0, 0, - D ^ 2, 0)).Δ = 64 * D ^ 6 := by
    show - (0 ^ 2 + 4 * 0) ^ 2 * (0 ^ 2 * 0 + 4 * 0 * 0 - 0 * 0 * (- D ^ 2) + 0 * 0 ^ 2 - (- D ^ 2) ^ 2) - 8 * (2 * (- D ^ 2) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 + 9 * (0 ^ 2 + 4 * 0) * (2 * (- D ^ 2) + 0 * 0) * (0 ^ 2 + 4 * 0) = 64 * D ^ 6
    ring
  have hDeltaNe : (W (0, 0, 0, - D ^ 2, 0)).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hD)
  have hRatio : (W (0, 0, 0, - D ^ 2, 0)).c₄ ^ 3 / (W (0, 0, 0, - D ^ 2, 0)).Δ = 1728 := by
    rw [hC4, hDelta]
    field_simp [hD]
    ring
  have hEqAB : a = b → (c ^ 2 = 2 * a ^ 2 ∧ 2 * D = a ^ 2) := by
    intro hab
    constructor
    · linear_combination - hTri - (a + b) * hab
    · linear_combination - hArea - a * hab
  exact ⟨hFwd, hFwdNeg, hSwap, hSwapNeg, hPt0, hPtD, hPtND, ha, hac, hbc, hYF, hRecB, hRecA, hRecC, hFact, hRevTri, hRevArea, hX, hXm, hXD, hXnD, hXY, hB2, hB4, hB6, hB8, hC4, hC6, hDelta, hDeltaNe, hRatio, hEqAB⟩
