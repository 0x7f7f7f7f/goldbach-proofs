import Mathlib

theorem Conjectures.CenterManuscripts.CinnabarFennelTrellis : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (c : ℤ × ℤ × ℤ × ℤ × ℤ) (x y : ℚ), (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → ∃ (d : ℕ) (X Y : ℤ), d ≠ 0 ∧ x = (X : ℚ) / (d : ℚ) ^ 2 ∧ y = (Y : ℚ) / (d : ℚ) ^ 3 ∧ Y ^ 2 + c.1 * X * Y * (d : ℤ) + c.2.2.1 * Y * (d : ℤ) ^ 3 = X ^ 3 + c.2.1 * X ^ 2 * (d : ℤ) ^ 2 + c.2.2.2.1 * X * (d : ℤ) ^ 4 + c.2.2.2.2 * (d : ℤ) ^ 6 ∧ ∀ (X' Y' : ℤ), x = (X' : ℚ) / (d : ℚ) ^ 2 → y = (Y' : ℚ) / (d : ℚ) ^ 3 → X' = X ∧ Y' = Y) := by
  intro W c x y h
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' : y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y = x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ) := h
  have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos x).ne'
  have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos y).ne'
  have hd : ((x.den * y.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (Rat.den_pos x).ne' (Rat.den_pos y).ne')
  have hdq : (x.den : ℚ) * (y.den : ℚ) ≠ 0 := mul_ne_zero hdx hdy
  have hnumx : (x.num : ℚ) = x * (x.den : ℚ) := by
    have he := congrArg (fun t : ℚ => t * (x.den : ℚ)) (Rat.num_div_den x)
    rwa [div_mul_cancel₀ _ hdx] at he
  have hnumy : (y.num : ℚ) = y * (y.den : ℚ) := by
    have he := congrArg (fun t : ℚ => t * (y.den : ℚ)) (Rat.num_div_den y)
    rwa [div_mul_cancel₀ _ hdy] at he
  obtain ⟨X, hX⟩ : ∃ X : ℤ, (X : ℚ) = x * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := ⟨x.num * (x.den : ℤ) * (y.den : ℤ) ^ 2, by push_cast; linear_combination ((x.den : ℚ) * (y.den : ℚ) ^ 2) * hnumx⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, (Y : ℚ) = y * ((x.den : ℚ) * (y.den : ℚ)) ^ 3 := ⟨y.num * (x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2, by push_cast; linear_combination ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) * hnumy⟩
  refine ⟨x.den * y.den, X, Y, mul_ne_zero (Rat.den_pos x).ne' (Rat.den_pos y).ne', ?_, ?_, ?_, ?_⟩
  · rw [hX]
    push_cast
    exact (mul_div_cancel_right₀ x (pow_ne_zero 2 hdq)).symm
  · rw [hY]
    push_cast
    exact (mul_div_cancel_right₀ y (pow_ne_zero 3 hdq)).symm
  · have hcast : ((Y ^ 2 + c.1 * X * Y * ((x.den * y.den : ℕ) : ℤ) + c.2.2.1 * Y * ((x.den * y.den : ℕ) : ℤ) ^ 3 : ℤ) : ℚ) = ((X ^ 3 + c.2.1 * X ^ 2 * ((x.den * y.den : ℕ) : ℤ) ^ 2 + c.2.2.2.1 * X * ((x.den * y.den : ℕ) : ℤ) ^ 4 + c.2.2.2.2 * ((x.den * y.den : ℕ) : ℤ) ^ 6 : ℤ) : ℚ) := by
      push_cast
      rw [hX, hY]
      linear_combination (((x.den : ℚ) * (y.den : ℚ)) ^ 6) * h'
    exact Int.cast_inj.mp hcast
  · intro X' Y' hx' hy'
    have hx : x = (X : ℚ) / ((x.den * y.den : ℕ) : ℚ) ^ 2 := by
      rw [hX]
      push_cast
      exact (mul_div_cancel_right₀ x (pow_ne_zero 2 hdq)).symm
    have hy : y = (Y : ℚ) / ((x.den * y.den : ℕ) : ℚ) ^ 3 := by
      rw [hY]
      push_cast
      exact (mul_div_cancel_right₀ y (pow_ne_zero 3 hdq)).symm
    constructor
    · have he : (X' : ℚ) = (X : ℚ) := mul_right_cancel₀ (pow_ne_zero 2 hd) ((div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd)).mp (hx'.symm.trans hx))
      exact_mod_cast he
    · have he : (Y' : ℚ) = (Y : ℚ) := mul_right_cancel₀ (pow_ne_zero 3 hd) ((div_eq_div_iff (pow_ne_zero 3 hd) (pow_ne_zero 3 hd)).mp (hy'.symm.trans hy))
      exact_mod_cast he
