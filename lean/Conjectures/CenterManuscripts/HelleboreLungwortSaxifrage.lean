import Mathlib

theorem Conjectures.CenterManuscripts.HelleboreLungwortSaxifrage : let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a x y z U V : ℚ, a ≠ 0 → a - 1 ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 2 + y ^ 2 = 1 → a * x ^ 2 + z ^ 2 = 1 → (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation U V → U + 3 + 3 * a ≠ 0 → V ≠ 0 → ((W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation (9 / x ^ 2 - 3 - 3 * a) (27 * y * z / x ^ 3) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation (9 / x ^ 2 - 3 - 3 * a) (- (27 * y * z / x ^ 3)) ∧ x ^ 2 = 9 / ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) ∧ y ^ 2 = ((9 / x ^ 2 - 3 - 3 * a) - 6 + 3 * a) / ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) ∧ z ^ 2 = ((9 / x ^ 2 - 3 - 3 * a) + 3 - 6 * a) / ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) ∧ (9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a ≠ 0 ∧ (27 * y * z / x ^ 3) ≠ 0 ∧ (9 / x ^ 2 - 3 - 3 * a) ≠ - 3 - 3 * a ∧ (9 / x ^ 2 - 3 - 3 * a) ≠ 6 - 3 * a ∧ (9 / x ^ 2 - 3 - 3 * a) ≠ 6 * a - 3 ∧ 9 / (U + 3 + 3 * a) + (U - 6 + 3 * a) / (U + 3 + 3 * a) = 1 ∧ a * (9 / (U + 3 + 3 * a)) + (U + 3 - 6 * a) / (U + 3 + 3 * a) = 1 ∧ (U - 6 + 3 * a) * (U + 3 - 6 * a) = V ^ 2 / (U + 3 + 3 * a) ∧ V ^ 2 = U ^ 3 + (- 27 * (a ^ 2 - a + 1)) * U + (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) ∧ V ^ 2 = (U + 3 + 3 * a) * (U - 6 + 3 * a) * (U + 3 - 6 * a) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation (- 3 - 3 * a) 0 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation (6 - 3 * a) 0 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).toAffine.Equation (6 * a - 3) 0 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).b₂ = 0 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).b₄ = - 54 * (a ^ 2 - a + 1) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).b₆ = - 108 * (a - 2) * (a + 1) * (2 * a - 1) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).b₈ = - 729 * (a ^ 2 - a + 1) ^ 2 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).c₄ = 1296 * (a ^ 2 - a + 1) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).c₆ = 23328 * (a - 2) * (a + 1) * (2 * a - 1) ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).Δ = 8503056 * a ^ 2 * (a - 1) ^ 2 ∧ (W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1)))).Δ ≠ 0) := by
  intro W a x y z U V ha ha1 hx hy hz h1 h2 hUV hden hV
  have hWdef : W (0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))) = (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ) := rfl
  rw [hWdef] at hUV ⊢
  have hEq : ∀ X Y : ℚ, (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + (- 27 * (a ^ 2 - a + 1)) * X + (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) := by
    intro X Y
    rw [WeierstrassCurve.Affine.equation_iff]
    show Y ^ 2 + 0 * X * Y + 0 * Y = X ^ 3 + 0 * X ^ 2 + (- 27 * (a ^ 2 - a + 1)) * X + (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) ↔
      Y ^ 2 = X ^ 3 + (- 27 * (a ^ 2 - a + 1)) * X + (- 27 * (a - 2) * (a + 1) * (2 * a - 1))
    constructor <;> intro h <;> linear_combination h
  have hy2 : y ^ 2 = 1 - x ^ 2 := by linear_combination h1
  have hz2 : z ^ 2 = 1 - a * x ^ 2 := by linear_combination h2
  have hdenX : (9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a = 9 / x ^ 2 := by ring
  have hY2 : (27 * y * z / x ^ 3) ^ 2 =
      729 * (1 - x ^ 2) * (1 - a * x ^ 2) / x ^ 6 := by
    have htmp : (27 * y * z / x ^ 3) ^ 2 = 729 * y ^ 2 * z ^ 2 / x ^ 6 := by
      field_simp
      ring
    rw [htmp, hy2, hz2]
  have hforward : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation (9 / x ^ 2 - 3 - 3 * a)
      (27 * y * z / x ^ 3) := by
    rw [hEq, hY2]
    field_simp [hx] <;> ring
  have hforwardNeg : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation (9 / x ^ 2 - 3 - 3 * a)
      (- (27 * y * z / x ^ 3)) := by
    rw [hEq]
    have hneg : (- (27 * y * z / x ^ 3)) ^ 2 = (27 * y * z / x ^ 3) ^ 2 := by ring
    rw [hneg, hY2]
    field_simp [hx] <;> ring
  have hrecx : x ^ 2 = 9 / ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) := by
    rw [hdenX]
    field_simp [hx]
  have hrecy : y ^ 2 = ((9 / x ^ 2 - 3 - 3 * a) - 6 + 3 * a) /
      ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) := by
    have hnum : (9 / x ^ 2 - 3 - 3 * a) - 6 + 3 * a = 9 / x ^ 2 - 9 := by ring
    rw [hnum, hdenX]
    have hratio : (9 / x ^ 2 - 9) / (9 / x ^ 2) = 1 - x ^ 2 := by
      field_simp [hx] <;> ring
    rw [hratio]
    linear_combination h1
  have hrecz : z ^ 2 = ((9 / x ^ 2 - 3 - 3 * a) + 3 - 6 * a) /
      ((9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a) := by
    have hnum : (9 / x ^ 2 - 3 - 3 * a) + 3 - 6 * a = 9 / x ^ 2 - 9 * a := by ring
    rw [hnum, hdenX]
    have hratio : (9 / x ^ 2 - 9 * a) / (9 / x ^ 2) = 1 - a * x ^ 2 := by
      field_simp [hx] <;> ring
    rw [hratio]
    linear_combination h2
  have hdenXne : (9 / x ^ 2 - 3 - 3 * a) + 3 + 3 * a ≠ 0 := by
    rw [hdenX]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  have hYne : (27 * y * z / x ^ 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy) hz) (pow_ne_zero 3 hx)
  have hXne1 : (9 / x ^ 2 - 3 - 3 * a) ≠ - 3 - 3 * a := by
    intro h
    have h9 : (9 : ℚ) / x ^ 2 = 0 := by linear_combination h
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hx) h9
  have hXne2 : (9 / x ^ 2 - 3 - 3 * a) ≠ 6 - 3 * a := by
    intro h
    have h9 : (9 : ℚ) / x ^ 2 = 9 := by linear_combination h
    have hx2 : x ^ 2 = 1 := by
      field_simp [hx] at h9
      linarith
    have hy0 : y ^ 2 = 0 := by linear_combination h1 - hx2
    exact hy ((pow_eq_zero_iff (by norm_num)).mp hy0)
  have hXne3 : (9 / x ^ 2 - 3 - 3 * a) ≠ 6 * a - 3 := by
    intro h
    have h9 : (9 : ℚ) / x ^ 2 = 9 * a := by linear_combination h
    have hax2 : a * x ^ 2 = 1 := by
      field_simp [hx] at h9
      linarith
    have hz0 : z ^ 2 = 0 := by linear_combination h2 - hax2
    exact hz ((pow_eq_zero_iff (by norm_num)).mp hz0)
  have hUVeq : V ^ 2 = U ^ 3 + (- 27 * (a ^ 2 - a + 1)) * U + (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) := (hEq U V).mp hUV
  have hrev1 : 9 / (U + 3 + 3 * a) + (U - 6 + 3 * a) / (U + 3 + 3 * a) = 1 := by
    field_simp [hden] <;> ring
  have hrev2 : a * (9 / (U + 3 + 3 * a)) + (U + 3 - 6 * a) / (U + 3 + 3 * a) = 1 := by
    rw [← mul_div_assoc, ← add_div]
    have hnum : a * 9 + (U + 3 - 6 * a) = U + 3 + 3 * a := by ring
    rw [hnum]
    exact div_self hden
  have hrev3 : (U - 6 + 3 * a) * (U + 3 - 6 * a) = V ^ 2 / (U + 3 + 3 * a) := by
    rw [hUVeq]
    field_simp [hden] <;> ring
  have hfact : V ^ 2 = (U + 3 + 3 * a) * (U - 6 + 3 * a) * (U + 3 - 6 * a) := by
    rw [hUVeq]
    ring
  have hroot1 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation (- 3 - 3 * a) 0 := by
    rw [hEq]
    ring
  have hroot2 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation (6 - 3 * a) 0 := by
    rw [hEq]
    ring
  have hroot3 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).toAffine.Equation (6 * a - 3) 0 := by
    rw [hEq]
    ring
  have hb2 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ = 0 := by
    unfold WeierstrassCurve.b₂
    show (0 : ℚ) ^ 2 + 4 * 0 = 0
    ring
  have hb4 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₄ = - 54 * (a ^ 2 - a + 1) := by
    unfold WeierstrassCurve.b₄
    show 2 * (- 27 * (a ^ 2 - a + 1)) + 0 * 0 = - 54 * (a ^ 2 - a + 1)
    ring
  have hb6 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₆ = - 108 * (a - 2) * (a + 1) * (2 * a - 1) := by
    unfold WeierstrassCurve.b₆
    show (0 : ℚ) ^ 2 + 4 * (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) = - 108 * (a - 2) * (a + 1) * (2 * a - 1)
    ring
  have hb8 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₈ = - 729 * (a ^ 2 - a + 1) ^ 2 := by
    unfold WeierstrassCurve.b₈
    show (0 : ℚ) ^ 2 * (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) + 4 * 0 * (- 27 * (a - 2) * (a + 1) * (2 * a - 1)) - 0 * 0 * (- 27 * (a ^ 2 - a + 1)) + 0 * (0 : ℚ) ^ 2 -
        (- 27 * (a ^ 2 - a + 1)) ^ 2 = - 729 * (a ^ 2 - a + 1) ^ 2
    ring
  have hc4 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).c₄ = 1296 * (a ^ 2 - a + 1) := by
    have hform : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).c₄ = (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ ^ 2 - 24 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₄ := rfl
    rw [hform, hb2, hb4]
    ring
  have hc6 : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).c₆ = 23328 * (a - 2) * (a + 1) * (2 * a - 1) := by
    have hform : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).c₆ = - (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ ^ 3 + 36 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₄ -
        216 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₆ := rfl
    rw [hform, hb2, hb4, hb6]
    ring
  have hDelta : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).Δ = 8503056 * a ^ 2 * (a - 1) ^ 2 := by
    have hform : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).Δ = - (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ ^ 2 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₈ - 8 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₄ ^ 3 -
        27 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₆ ^ 2 + 9 * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₂ * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₄ * (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).b₆ := rfl
    rw [hform, hb2, hb4, hb6, hb8]
    ring
  have hDeltaNe : (⟨0, 0, 0, (- 27 * (a ^ 2 - a + 1)), (- 27 * (a - 2) * (a + 1) * (2 * a - 1))⟩ : WeierstrassCurve ℚ).Δ ≠ 0 := by
    rw [hDelta]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
      (pow_ne_zero 2 ha1)
  exact ⟨hforward, hforwardNeg, hrecx, hrecy, hrecz, hdenXne, hYne, hXne1,
    hXne2, hXne3, hrev1, hrev2, hrev3, hUVeq, hfact, hroot1, hroot2, hroot3,
    hb2, hb4, hb6, hb8, hc4, hc6, hDelta, hDeltaNe⟩
