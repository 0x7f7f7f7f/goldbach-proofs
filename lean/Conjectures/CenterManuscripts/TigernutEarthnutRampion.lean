import Mathlib

theorem Conjectures.CenterManuscripts.TigernutEarthnutRampion : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y : ℚ, -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e) ≠ 0 → (2 * y + a * x + c) ≠ 0 → (W (a, b, c, d, e)).toAffine.Equation x y → (((W (a, b, c, d, e)).toAffine.Equation (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * ((((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) - x) + y)) ∧ ((W (a, b, c, d, e)).toAffine.Equation (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) (- (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * ((((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) - x) + y) - a * (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) - c)) ∧ (∀ t : ℚ, t ^ 3 + b * t ^ 2 + d * t + e - (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * (t - x) + y) ^ 2 - a * t * (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * (t - x) + y) - c * (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * (t - x) + y) = (t - x) ^ 2 * (t - (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x))) ∧ (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) * (2 * y + a * x + c) = (3 * x ^ 2 + 2 * b * x + d - a * y)) ∧ ((((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x) = (x ^ 4 - (a * c + 2 * d) * x ^ 2 - 2 * c ^ 2 * x - 8 * e * x + (d ^ 2 + a * c * d - b * c ^ 2 - a ^ 2 * e - 4 * b * e)) / (2 * y + a * x + c) ^ 2) ∧ ((2 * y + a * x + c) ^ 2 = 4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 2 * (a * c + 2 * d) * x + (c ^ 2 + 4 * e)) ∧ ((W (a, b, c, d, e)).toAffine.Equation x (- y - a * x - c)) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e) ∧ (((3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c)) / (2 * (- y - a * x - c) + a * x + c)) = - (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) + a)) ∧ ((((3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c)) / (2 * (- y - a * x - c) + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c)) / (2 * (- y - a * x - c) + a * x + c)) - b - 2 * x) = (((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) ^ 2 + a * ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) - b - 2 * x)) ∧ (((3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c)) / (2 * (- y - a * x - c) + a * x + c)) * (2 * (- y - a * x - c) + a * x + c) = (3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c))) ∧ ((W (a, b, c, d, e)).b₂ = a ^ 2 + 4 * b) ∧ ((W (a, b, c, d, e)).b₄ = a * c + 2 * d) ∧ ((W (a, b, c, d, e)).b₆ = c ^ 2 + 4 * e) ∧ ((W (a, b, c, d, e)).b₈ = a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) ∧ ((W (a, b, c, d, e)).c₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)) ∧ ((W (a, b, c, d, e)).c₆ = -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e)) ∧ ((W (a, b, c, d, e)).Δ = -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)) ∧ ((W (a, b, c, d, e)).Δ ≠ 0) ∧ ((W (a, b, c, d, e)).c₄ ^ 3 - (W (a, b, c, d, e)).c₆ ^ 2 = 1728 * (W (a, b, c, d, e)).Δ))) := by
  intro W a b c d e x y hΔ hD hxeq
  dsimp only [W] at hxeq ⊢
  simp only [WeierstrassCurve.Affine.equation_iff] at hxeq
  set m := ((3 * x ^ 2 + 2 * b * x + d - a * y) / (2 * y + a * x + c)) with hmdef
  set n := ((3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c)) / (2 * (- y - a * x - c) + a * x + c)) with hndef
  set PP := (m ^ 2 + a * m - b - 2 * x) with hPPdef
  set RR := (m * (PP - x) + y) with hRRdef
  set QQ := (n ^ 2 + a * n - b - 2 * x) with hQQdef
  clear_value RR QQ PP n m
  have hx' : y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e := hxeq
  have hm : m * (2 * y + a * x + c) = (3 * x ^ 2 + 2 * b * x + d - a * y) := by
    rw [hmdef]
    exact div_mul_cancel₀ _ hD
  have hDn : 2 * (- y - a * x - c) + a * x + c ≠ 0 := by
    have h1 : 2 * (- y - a * x - c) + a * x + c = - (2 * y + a * x + c) := by ring
    rw [h1]
    exact neg_ne_zero.mpr hD
  have hn' : n * (2 * (- y - a * x - c) + a * x + c) = 3 * x ^ 2 + 2 * b * x + d - a * (- y - a * x - c) := by
    rw [hndef]
    exact div_mul_cancel₀ _ hDn
  have hneggen : ∀ a c P R : ℚ, (- R - a * P - c) ^ 2 + a * P * (- R - a * P - c) + c * (- R - a * P - c) = R ^ 2 + a * P * R + c * R := by
    intro a c P R
    ring
  have hxneg : (- y - a * x - c) ^ 2 + a * x * (- y - a * x - c) + c * (- y - a * x - c) = x ^ 3 + b * x ^ 2 + d * x + e := by
    rw [hneggen]
    exact hx'
  have hfact : ∀ t : ℚ, t ^ 3 + b * t ^ 2 + d * t + e - (m * (t - x) + y) ^ 2 - a * t * (m * (t - x) + y) - c * (m * (t - x) + y) = (t - x) ^ 2 * (t - PP) := by
    intro t
    linear_combination -hx' + (x - t) * hm + (t - x) ^ 2 * hPPdef
  have hPR : RR ^ 2 + a * PP * RR + c * RR = PP ^ 3 + b * PP ^ 2 + d * PP + e := by
    have h1 := hfact PP
    simp only [sub_self, mul_zero] at h1
    linear_combination -h1 + (RR + (m * (PP - x) + y) + a * PP + c) * hRRdef
  have hPneg : (- RR - a * PP - c) ^ 2 + a * PP * (- RR - a * PP - c) + c * (- RR - a * PP - c) = PP ^ 3 + b * PP ^ 2 + d * PP + e := by
    rw [hneggen]
    exact hPR
  have hPexp : PP = (x ^ 4 - (a * c + 2 * d) * x ^ 2 - 2 * c ^ 2 * x - 8 * e * x + (d ^ 2 + a * c * d - b * c ^ 2 - a ^ 2 * e - 4 * b * e)) / (2 * y + a * x + c) ^ 2 := by
    rw [hPPdef, eq_div_iff (pow_ne_zero 2 hD)]
    linear_combination (-(a ^ 2 + 4 * b + 8 * x)) * hx' + (m * (2 * y + a * x + c) + (3 * x ^ 2 + 2 * b * x + d - a * y) + a * (2 * y + a * x + c)) * hm


  have hDsq : (2 * y + a * x + c) ^ 2 = 4 * x ^ 3 + (a ^ 2 + 4 * b) * x ^ 2 + 2 * (a * c + 2 * d) * x + (c ^ 2 + 4 * e) := by
    linear_combination 4 * hx'
  have hn : n = - (m + a) := by
    apply mul_right_cancel₀ hDn
    linear_combination hn' - hm
  have hPn : QQ = PP := by
    rw [hQQdef, hPPdef, hn]
    ring



  have hb2 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₂ = a ^ 2 + 4 * b := by
    simp only [WeierstrassCurve.b₂]
  have hb4 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₄ = a * c + 2 * d := by
    simp only [WeierstrassCurve.b₄]
    ring
  have hb6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₆ = c ^ 2 + 4 * e := by
    simp only [WeierstrassCurve.b₆]
  have hb8 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₈ = a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2 := by
    simp only [WeierstrassCurve.b₈]
  have hc4 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ = (a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d) := by
    simp only [WeierstrassCurve.c₄]
    rw [hb2, hb4]
  have hc6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ = -(a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e) := by
    simp only [WeierstrassCurve.c₆]
    rw [hb2, hb4, hb6]
  have hΔeq : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ = -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e) := by
    simp only [WeierstrassCurve.Δ]
    rw [hb2, hb4, hb6, hb8]
  have hΔne : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ ≠ 0 := by
    rw [hΔeq]
    exact hΔ
  have hgen : ∀ X Y Z W8 : ℚ, W8 = (X * Z - Y ^ 2) / 4 → (X ^ 2 - 24 * Y) ^ 3 - (-X ^ 3 + 36 * X * Y - 216 * Z) ^ 2 = 1728 * (-X ^ 2 * W8 - 8 * Y ^ 3 - 27 * Z ^ 2 + 9 * X * Y * Z) := by
    intro X Y Z W8 hW8
    linear_combination (1728 * X ^ 2) * hW8
  have hc4c6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ ^ 3 - (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ ^ 2 = 1728 * (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ := by
    rw [hc4, hc6, hΔeq]
    exact hgen _ _ _ _ (by ring)
  exact ⟨(WeierstrassCurve.Affine.equation_iff _ _).mpr hPR, (WeierstrassCurve.Affine.equation_iff _ _).mpr hPneg, hfact, hm, hPexp, hDsq, (WeierstrassCurve.Affine.equation_iff _ _).mpr hxneg, hx', hn, hPn, hn', hb2, hb4, hb6, hb8, hc4, hc6, hΔeq, hΔne, hc4c6⟩
