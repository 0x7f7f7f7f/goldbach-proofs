import Mathlib

theorem Conjectures.CenterManuscripts.AjwainAsafoetidaSumac : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y : ℚ, let C4v := ((a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)); let C6v := (- (a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e)); let DELv := (- (a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)); let XXv := (x + (a ^ 2 + 4 * b) / 12); let YYv := (y + (a * x + c) / 2); let X1v := (36 * x + 3 * (a ^ 2 + 4 * b)); let Y1v := (108 * (2 * y + a * x + c)); DELv ≠ 0 → (W (a, b, c, d, e)).toAffine.Equation x y → (((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).toAffine.Equation XXv YYv) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).toAffine.Equation X1v Y1v) ∧ ((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).toAffine.Equation XXv (- YYv)) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).toAffine.Equation X1v (- Y1v)) ∧ ((W (a, b, c, d, e)).toAffine.Equation x (- y - a * x - c)) ∧ (y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e) ∧ (X1v = 36 * XXv) ∧ (Y1v = 216 * YYv) ∧ (4 * (- C4v / 48) ^ 3 + 27 * (- C6v / 864) ^ 2 = - DELv / 16) ∧ ((W (a, b, c, d, e)).Δ ≠ 0) ∧ ((W (a, b, c, d, e)).c₄ ^ 3 - (W (a, b, c, d, e)).c₆ ^ 2 = 1728 * (W (a, b, c, d, e)).Δ) ∧ (C4v ^ 3 / DELv * DELv = C4v ^ 3) ∧ ((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).c₄ = C4v) ∧ ((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).c₆ = C6v) ∧ ((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).Δ = DELv) ∧ ((W (0, 0, 0, (- C4v / 48), (- C6v / 864))).c₄ ^ 3 / DELv = C4v ^ 3 / DELv) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).c₄ = 1296 * C4v) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).c₆ = 46656 * C6v) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).Δ = 2176782336 * DELv) ∧ ((W (0, 0, 0, (-27 * C4v), (-54 * C6v))).c₄ ^ 3 / (2176782336 * DELv) = C4v ^ 3 / DELv))) := by
  intro W a b c d e x y C4v C6v DELv XXv YYv X1v Y1v hΔ hxeq
  dsimp only [W] at hxeq ⊢
  simp only [WeierstrassCurve.Affine.equation_iff] at hxeq
  have hC4def : C4v = ((a ^ 2 + 4 * b) ^ 2 - 24 * (a * c + 2 * d)) := rfl
  have hC6def : C6v = (- (a ^ 2 + 4 * b) ^ 3 + 36 * (a ^ 2 + 4 * b) * (a * c + 2 * d) - 216 * (c ^ 2 + 4 * e)) := rfl
  have hDELdef : DELv = (- (a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2) - 8 * (a * c + 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 + 4 * b) * (a * c + 2 * d) * (c ^ 2 + 4 * e)) := rfl
  have hXXdef : XXv = (x + (a ^ 2 + 4 * b) / 12) := rfl
  have hYYdef : YYv = (y + (a * x + c) / 2) := rfl
  have hX1def : X1v = (36 * x + 3 * (a ^ 2 + 4 * b)) := rfl
  have hY1def : Y1v = (108 * (2 * y + a * x + c)) := rfl
  set PP := (- C4v / 48) with hPPdef
  set QQ := (- C6v / 864) with hQQdef
  clear_value QQ PP
  have hx' : y ^ 2 + a * x * y + c * y = x ^ 3 + b * x ^ 2 + d * x + e := hxeq
  have hshort : YYv ^ 2 = XXv ^ 3 + PP * XXv + QQ := by
    rw [hYYdef, hXXdef, hPPdef, hQQdef, hC4def, hC6def]
    linear_combination hx'
  have hscaled : Y1v ^ 2 = X1v ^ 3 + (-27 * C4v) * X1v + (-54 * C6v) := by
    rw [hY1def, hX1def, hC4def, hC6def]
    linear_combination 46656 * hx'
  have hX1X : X1v = 36 * XXv := by
    rw [hX1def, hXXdef]
    ring
  have hY1Y : Y1v = 216 * YYv := by
    rw [hY1def, hYYdef]
    ring
  have hneggen : ∀ a c P R : ℚ, (- R - a * P - c) ^ 2 + a * P * (- R - a * P - c) + c * (- R - a * P - c) = R ^ 2 + a * P * R + c * R := by
    intro a c P R
    ring
  have hxneg : (- y - a * x - c) ^ 2 + a * x * (- y - a * x - c) + c * (- y - a * x - c) = x ^ 3 + b * x ^ 2 + d * x + e := by
    rw [hneggen]
    exact hx'
  have hb2 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₂ = a ^ 2 + 4 * b := by
    simp only [WeierstrassCurve.b₂]
  have hb4 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₄ = a * c + 2 * d := by
    simp only [WeierstrassCurve.b₄]
    ring
  have hb6 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₆ = c ^ 2 + 4 * e := by
    simp only [WeierstrassCurve.b₆]
  have hb8 : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).b₈ = a ^ 2 * e + 4 * b * e - a * c * d + b * c ^ 2 - d ^ 2 := by
    simp only [WeierstrassCurve.b₈]
  have hc4o : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ = C4v := by
    simp only [WeierstrassCurve.c₄]
    rw [hb2, hb4, hC4def]
  have hc6o : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ = C6v := by
    simp only [WeierstrassCurve.c₆]
    rw [hb2, hb4, hb6, hC6def]
  have hΔo : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ = DELv := by
    simp only [WeierstrassCurve.Δ]
    rw [hb2, hb4, hb6, hb8, hDELdef]
  have hΔne : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ ≠ 0 := by
    rw [hΔo]
    exact hΔ
  have hgen : ∀ X Y Z W8 : ℚ, W8 = (X * Z - Y ^ 2) / 4 → (X ^ 2 - 24 * Y) ^ 3 - (- X ^ 3 + 36 * X * Y - 216 * Z) ^ 2 = 1728 * (- X ^ 2 * W8 - 8 * Y ^ 3 - 27 * Z ^ 2 + 9 * X * Y * Z) := by
    intro X Y Z W8 hW8
    linear_combination (1728 * X ^ 2) * hW8
  have hC4C6 : C4v ^ 3 - C6v ^ 2 = 1728 * DELv := by
    rw [hC4def, hC6def, hDELdef]
    exact hgen _ _ _ _ (by ring)
  have hc4c6o : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₄ ^ 3 - (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).c₆ ^ 2 = 1728 * (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).Δ := by
    rw [hc4o, hc6o, hΔo]
    exact hC4C6
  have hdisc : 4 * PP ^ 3 + 27 * QQ ^ 2 = - DELv / 16 := by
    rw [hPPdef, hQQdef]
    linear_combination (-(1 / 27648 : ℚ)) * hC4C6
  have hsc4 : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).c₄ = C4v := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    rw [hPPdef]
    ring
  have hsc6 : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).c₆ = C6v := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    rw [hQQdef]
    ring
  have hsΔ : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).Δ = DELv := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (-16) * hdisc
  have hscaledc4 : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).c₄ = 1296 * C4v := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hscaledc6 : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).c₆ = 46656 * C6v := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hscaledΔ : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).Δ = 2176782336 * DELv := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination 1259712 * hC4C6
  have hjorig : C4v ^ 3 / DELv * DELv = C4v ^ 3 :=
    div_mul_cancel₀ _ hΔ
  have hjshort : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).c₄ ^ 3 / DELv = C4v ^ 3 / DELv := by
    rw [hsc4]
  have hjscaled : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).c₄ ^ 3 / (2176782336 * DELv) = C4v ^ 3 / DELv := by
    rw [hscaledc4, div_eq_div_iff (mul_ne_zero (by norm_num) hΔ) hΔ]
    ring
  have heqshort : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).toAffine.Equation XXv YYv :=
    (WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination hshort)
  have heqscaled : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).toAffine.Equation X1v Y1v :=
    (WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination hscaled)
  have heqshortneg : (⟨0, 0, 0, PP, QQ⟩ : WeierstrassCurve ℚ).toAffine.Equation XXv (- YYv) :=
    (WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination hshort)
  have heqscaledneg : (⟨0, 0, 0, -27 * C4v, -54 * C6v⟩ : WeierstrassCurve ℚ).toAffine.Equation X1v (- Y1v) :=
    (WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination hscaled)
  have heqneg : (⟨a, b, c, d, e⟩ : WeierstrassCurve ℚ).toAffine.Equation x (- y - a * x - c) :=
    (WeierstrassCurve.Affine.equation_iff _ _).mpr hxneg
  exact ⟨heqshort, heqscaled, heqshortneg, heqscaledneg, heqneg, hx', hX1X, hY1Y, hdisc, hΔne, hc4c6o, hjorig, hsc4, hsc6, hsΔ, hjshort, hscaledc4, hscaledc6, hscaledΔ, hjscaled⟩
