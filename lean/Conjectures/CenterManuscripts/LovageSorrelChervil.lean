import Mathlib

theorem Conjectures.CenterManuscripts.LovageSorrelChervil : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y : ℚ, let B2v := (a ^ 2 + 4 * b); let B4v := (a * c + 2 * d); let B6v := (c ^ 2 + 4 * e); let B8v := (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2); let DELv := (- B2v ^ 2 * B8v - 8 * B4v ^ 3 - 27 * B6v ^ 2 + 9 * B2v * B4v * B6v); let Nv := (x ^ 4 - B4v * x ^ 2 - 2 * B6v * x - B8v); let Dv := ((2 * y + a * x + c) ^ 2); let Uv := (-48 * x ^ 2 - 8 * B2v * x + B2v ^ 2 - 32 * B4v); let Vv := (12 * x ^ 3 - B2v * x ^ 2 - 10 * B4v * x + B2v * B4v - 27 * B6v); DELv ≠ 0 → (W (a, b, c, d, e)).toAffine.Equation x y → 2 * y + a * x + c ≠ 0 → (((W (a, b, c, d, e)).toAffine.Equation x (- y - a * x - c)) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e) ∧ (Dv = 4 * x ^ 3 + B2v * x ^ 2 + 2 * B4v * x + B6v) ∧ (Nv = x ^ 4 - (a * c + 2 * d) * x ^ 2 - 2 * (c ^ 2 + 4 * e) * x - (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2)) ∧ (Uv = -48 * x ^ 2 - 8 * (a ^ 2 + 4 * b) * x + (a ^ 2 + 4 * b) ^ 2 - 32 * (a * c + 2 * d)) ∧ (Vv = 12 * x ^ 3 - (a ^ 2 + 4 * b) * x ^ 2 - 10 * (a * c + 2 * d) * x + (a ^ 2 + 4 * b) * (a * c + 2 * d) - 27 * (c ^ 2 + 4 * e)) ∧ (Uv * Nv + Vv * Dv = DELv) ∧ (4 * B8v = B2v * B6v - B4v ^ 2) ∧ (¬ (Nv = 0 ∧ Dv = 0)) ∧ (Dv ≠ 0) ∧ ((W (a, b, c, d, e)).b₂ = B2v) ∧ ((W (a, b, c, d, e)).b₄ = B4v) ∧ ((W (a, b, c, d, e)).b₆ = B6v) ∧ ((W (a, b, c, d, e)).b₈ = B8v) ∧ ((W (a, b, c, d, e)).c₄ = B2v ^ 2 - 24 * B4v) ∧ ((W (a, b, c, d, e)).c₆ = - B2v ^ 3 + 36 * B2v * B4v - 216 * B6v) ∧ ((W (a, b, c, d, e)).Δ = DELv) ∧ ((W (a, b, c, d, e)).Δ ≠ 0) ∧ ((W (a, b, c, d, e)).c₄ ^ 3 - (W (a, b, c, d, e)).c₆ ^ 2 = 1728 * (W (a, b, c, d, e)).Δ) ∧ (DELv = - (a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)))) := by
  intro W a b c d e x y B2v B4v B6v B8v DELv Nv Dv Uv Vv hΔ hxeq hw
  dsimp only [W] at hxeq ⊢
  simp only [WeierstrassCurve.Affine.equation_iff] at hxeq
  have hx' : y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e := hxeq
  have hneg : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).toAffine.Equation x (- y - a * x - c) := by
    simp only [WeierstrassCurve.Affine.equation_iff]
    linear_combination hx'
  have hD : Dv = 4 * x ^ 3 + B2v * x ^ 2 + 2 * B4v * x + B6v := by
    show (2 * y + a * x + c) ^ 2 = 4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 2 * (a * c + 2 * d) * x + (c ^ 2 + 4 * e)
    linear_combination 4 * hx'
  have hcore : Uv * Nv + Vv * Dv = DELv := by
    show (-48 * x ^ 2 - 8 * (a ^ 2 + 4 * b) * x + (a ^ 2 + 4 * b) ^ 2 - 32 * (a * c + 2 * d)) * (x ^ 4 - (a * c + 2 * d) * x ^ 2 - 2 * (c ^ 2 + 4 * e) * x - (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2)) + (12 * x ^ 3 - (a ^ 2 + 4 * b) * x ^ 2 - 10 * (a * c + 2 * d) * x + (a ^ 2 + 4 * b) * (a * c + 2 * d) - 27 * (c ^ 2 + 4 * e)) * (2 * y + a * x + c) ^ 2 = - (a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)
    linear_combination (4 * (12 * x ^ 3 - (a ^ 2 + 4 * b) * x ^ 2 - 10 * (a * c + 2 * d) * x + (a ^ 2 + 4 * b) * (a * c + 2 * d) - 27 * (c ^ 2 + 4 * e))) * hx'
  have hDne : Dv ≠ 0 := by
    show (2 * y + a * x + c) ^ 2 ≠ 0
    exact pow_ne_zero 2 hw
  have hnot : ¬ (Nv = 0 ∧ Dv = 0) := fun h => hDne h.2
  have hb2 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₂ = B2v := by
    show (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₂ = a ^ 2 + 4 * b
    simp only [WeierstrassCurve.b₂]
  have hb4 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₄ = B4v := by
    show (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₄ = a * c + 2 * d
    simp only [WeierstrassCurve.b₄]
    ring
  have hb6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₆ = B6v := by
    show (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₆ = c ^ 2 + 4 * e
    simp only [WeierstrassCurve.b₆]
  have hb8 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₈ = B8v := by
    show (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₈ = a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2
    simp only [WeierstrassCurve.b₈]
  have hc4 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ = B2v ^ 2 - 24 * B4v := by
    simp only [WeierstrassCurve.c₄]
    rw [hb2, hb4]
  have hc6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ = - B2v ^ 3 + 36 * B2v * B4v - 216 * B6v := by
    simp only [WeierstrassCurve.c₆]
    rw [hb2, hb4, hb6]
  have hΔo : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ = DELv := by
    simp only [WeierstrassCurve.Δ]
    rw [hb2, hb4, hb6, hb8]
  have hΔne : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ ≠ 0 := by
    rw [hΔo]
    exact hΔ
  have hc4c6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ ^ 3 - (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ ^ 2 = 1728 * (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ := by
    rw [hc4, hc6, hΔo]
    show ((a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)) ^ 3 - (- (a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e)) ^ 2 = 1728 * (- (a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e))
    ring
  refine ⟨hneg, hx', hD, rfl, rfl, rfl, hcore, ?_, hnot, hDne, hb2, hb4, hb6, hb8, hc4, hc6, hΔo, hΔne, hc4c6, rfl⟩
  show 4 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) = (a ^ 2 + 4 * b) * (c ^ 2 + 4 * e) - (a * c + 2 * d) ^ 2
  ring
