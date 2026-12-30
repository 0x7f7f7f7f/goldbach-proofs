import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubicOrbitFibres : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      (∀ x y z : k, x*z = y^3 → ∃ a b : k, x = a^3 ∧ y = a*b ∧ z = b^3) ∧
      (∀ a b c d : k,
        ((a^3 = c^3 ∧ a*b = c*d ∧ b^3 = d^3) ↔
          ∃ u : k, u^3 = 1 ∧ c = u*a ∧ d = u⁻¹*b))) := by
  intro k _ _
  constructor
  · intro x y z h
    by_cases hx : x = 0
    · subst hx
      rw [zero_mul] at h
      have hy : y = 0 := pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0) |>.mp h.symm
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 3)
      exact ⟨0, b, by simp, by simp [hy], hb.symm⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hx (by rw [← ha]; simp)
      refine ⟨a, y / a, ha.symm, (mul_div_cancel₀ _ ha0).symm, ?_⟩
      rw [div_pow, ha, ← h, mul_div_cancel_left₀ _ hx]
  · intro a b c d
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases ha : a = 0
      · subst ha
        have hc : c = 0 := by
          have : c^3 = 0 := by rw [← h1]; simp
          exact pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0) |>.mp this
        by_cases hb : b = 0
        · subst hb
          have hd : d = 0 := by
            have : d^3 = 0 := by rw [← h3]; simp
            exact pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0) |>.mp this
          exact ⟨1, by simp, by simp [hc], by simp [hd]⟩
        · have hd : d ≠ 0 := by
            rintro rfl
            exact hb (pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0) |>.mp (by rw [h3]; simp))
          refine ⟨b / d, ?_, by simp [hc], ?_⟩
          · rw [div_pow, h3, div_self (pow_ne_zero _ hd)]
          · rw [inv_div, div_mul_cancel₀ _ hb]
      · have hc : c ≠ 0 := by
          rintro rfl
          exact ha (pow_eq_zero_iff (by norm_num : (3:ℕ) ≠ 0) |>.mp (by rw [h1]; simp))
        refine ⟨c / a, ?_, (div_mul_cancel₀ _ ha).symm, ?_⟩
        · rw [div_pow, ← h1, div_self (pow_ne_zero _ ha)]
        · rw [inv_div]
          field_simp
          linear_combination -h2
    · rintro ⟨u, hu, rfl, rfl⟩
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      refine ⟨by rw [mul_pow, hu, one_mul], ?_, by rw [mul_pow, inv_pow, hu, inv_one, one_mul]⟩
      field_simp
