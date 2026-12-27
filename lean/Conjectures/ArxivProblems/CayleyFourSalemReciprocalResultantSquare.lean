import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemReciprocalResultantSquare : ∀ f : Polynomial ℤ, Polynomial.reverse f = f → Even f.natDegree → ∀ A B : ℤ, ∀ q : Polynomial ℤ, f = (Polynomial.X ^ 2 + 1) * q + Polynomial.C B * Polynomial.X + Polynomial.C A → ∀ U V : ℤ, ∀ r : Polynomial ℤ, f = (Polynomial.X ^ 2 + Polynomial.X + 1) * r + Polynomial.C V * Polynomial.X + Polynomial.C U → (∃ k : ℤ, A ^ 2 + B ^ 2 = k ^ 2) ∧ (∃ k : ℤ, U ^ 2 - U * V + V ^ 2 = k ^ 2) ∧ (5 ∣ A ^ 2 + B ^ 2 → 25 ∣ A ^ 2 + B ^ 2) ∧ (2 ∣ U ^ 2 - U * V + V ^ 2 → 4 ∣ U ^ 2 - U * V + V ^ 2) := by
  intro f hrev hdeg A B q hf U V r hr
  obtain ⟨m, hm⟩ := hdeg
  have hdeg2 : f.natDegree = 2 * m := by omega
  set E : ℂ → ℂ := fun z => Polynomial.eval₂ (Int.castRingHom ℂ) z f with hE
  have hrevE : ∀ z : ℂ, z ≠ 0 → E z⁻¹ * z ^ f.natDegree = E z := by
    intro z hz
    haveI : Invertible z := invertibleOfNonzero hz
    have h := Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) z f
    rw [hrev, invOf_eq_inv] at h
    exact h
  have hrem4 : ∀ z : ℂ, z ^ 2 + 1 = 0 → E z = (B : ℂ) * z + (A : ℂ) := by
    intro z hz
    have h1 : E z = (z ^ 2 + 1) * Polynomial.eval₂ (Int.castRingHom ℂ) z q +
        (B : ℂ) * z + (A : ℂ) := by
      simp only [hE, hf, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
      simp only [show ∀ n : ℤ, (Int.castRingHom ℂ) n = (n : ℂ) from fun n => rfl]
    rw [h1, hz]
    simp
  have hrem3 : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → E z = (V : ℂ) * z + (U : ℂ) := by
    intro z hz
    have h1 : E z = (z ^ 2 + z + 1) * Polynomial.eval₂ (Int.castRingHom ℂ) z r +
        (V : ℂ) * z + (U : ℂ) := by
      simp only [hE, hr, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
      simp only [show ∀ n : ℤ, (Int.castRingHom ℂ) n = (n : ℂ) from fun n => rfl]
    rw [h1, hz]
    simp
  have hsq4 : ∃ k : ℤ, A ^ 2 + B ^ 2 = k ^ 2 := by
    have hI : (Complex.I) ^ 2 + 1 = 0 := by simp
    have hnegI : (-Complex.I) ^ 2 + 1 = 0 := by simp
    have h := hrevE Complex.I Complex.I_ne_zero
    rw [Complex.inv_I, hdeg2, pow_mul] at h
    have hpow : (Complex.I ^ 2) ^ m = (-1 : ℂ) ^ m := by simp
    rw [hpow, hrem4 Complex.I hI, hrem4 (-Complex.I) hnegI] at h
    rcases Nat.even_or_odd m with hmpar | hmpar
    · rw [hmpar.neg_one_pow] at h
      have him := congrArg Complex.im h
      simp at him
      have hB : B = 0 := by
        have hB' : (B : ℝ) = 0 := by linarith
        exact_mod_cast hB'
      exact ⟨A, by rw [hB]; ring⟩
    · rw [hmpar.neg_one_pow] at h
      have hre := congrArg Complex.re h
      simp at hre
      have hA : A = 0 := by
        have hA' : (A : ℝ) = 0 := by linarith
        exact_mod_cast hA'
      exact ⟨B, by rw [hA]; ring⟩
  have hsq3 : ∃ k : ℤ, U ^ 2 - U * V + V ^ 2 = k ^ 2 := by
    set w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩ with hw
    have hwre : w.re = -1 / 2 := rfl
    have hwim : w.im = Real.sqrt 3 / 2 := rfl
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hw2 : w ^ 2 + w + 1 = 0 := by
      apply Complex.ext <;> simp [hw, pow_two] <;> nlinarith [hsqrt]
    have hw2' : w ^ 2 = -w - 1 := by linear_combination hw2
    have hw3 : w ^ 3 = 1 := by
      have h1 : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      rw [hw2, mul_zero] at h1
      linear_combination h1
    have hw4 : w ^ 4 = w := by
      have h1 : w ^ 4 = w ^ 3 * w := by ring
      rw [h1, hw3, one_mul]
    have hwne : w ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [hwim] at him
    have hwinv : w⁻¹ = w ^ 2 := by
      have h1 : w ^ 2 * w = 1 := by
        have h2 : w ^ 2 * w = w ^ 3 := by ring
        rw [h2, hw3]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    have hw2eq : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
      have h1 : (w ^ 2) ^ 2 = w ^ 4 := by ring
      rw [h1, hw4]
      linear_combination hw2
    have h := hrevE w hwne
    rw [hwinv, hdeg2, pow_mul, hrem3 w hw2, hrem3 (w ^ 2) hw2eq] at h
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hpow : (w ^ 2) ^ m = 1 ∨ (w ^ 2) ^ m = w ^ 2 ∨ (w ^ 2) ^ m = w := by
      rcases hmod with h0 | h0 | h0
      · left
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
        rw [ht, pow_mul]
        have h1 : (w ^ 2) ^ 3 = 1 := by
          have h2 : (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
          rw [h2, hw3, one_pow]
        rw [h1, one_pow]
      · right
        left
        obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
        rw [ht, pow_add, pow_mul]
        have h1 : (w ^ 2) ^ 3 = 1 := by
          have h2 : (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
          rw [h2, hw3, one_pow]
        rw [h1, one_pow, one_mul, pow_one]
      · right
        right
        obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
        rw [ht, pow_add, pow_mul]
        have h1 : (w ^ 2) ^ 3 = 1 := by
          have h2 : (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
          rw [h2, hw3, one_pow]
        rw [h1, one_pow, one_mul]
        have h2 : (w ^ 2) ^ 2 = w ^ 4 := by ring
        rw [h2, hw4]
    have hsqrtpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rcases hpow with hp | hp | hp
    · rw [hp, mul_one] at h
      have him := congrArg Complex.im h
      have hw2im : (w ^ 2).im = -Real.sqrt 3 / 2 := by
        have h1 : (w ^ 2).im = 2 * w.re * w.im := by simp [pow_two, Complex.mul_im]; ring
        rw [h1, hwre, hwim]
        ring
      simp [Complex.add_im, Complex.mul_im, hwim, hw2im] at him
      have hV : V = 0 := by
        rcases him with hbad | hV0
        · linarith [hsqrtpos]
        · exact_mod_cast hV0
      exact ⟨U, by rw [hV]; ring⟩
    · rw [hp] at h
      have hsim : ((V : ℂ) * w ^ 2 + (U : ℂ)) * w ^ 2 = (U : ℂ) * w ^ 2 + (V : ℂ) * w := by
        linear_combination (V : ℂ) * hw4
      rw [hsim] at h
      have him := congrArg Complex.im h
      have hw2im : (w ^ 2).im = -Real.sqrt 3 / 2 := by
        have h1 : (w ^ 2).im = 2 * w.re * w.im := by simp [pow_two, Complex.mul_im]; ring
        rw [h1, hwre, hwim]
        ring
      simp [Complex.add_im, Complex.mul_im, hwim, hw2im] at him
      have hU : U = 0 := by exact_mod_cast him
      exact ⟨V, by rw [hU]; ring⟩
    · rw [hp] at h
      have hsim : ((V : ℂ) * w ^ 2 + (U : ℂ)) * w = (V : ℂ) + (U : ℂ) * w := by
        linear_combination (V : ℂ) * hw3
      rw [hsim] at h
      have him := congrArg Complex.im h
      simp [Complex.add_im, Complex.mul_im, hwim] at him
      have hUV : U = V := by exact_mod_cast him
      exact ⟨U, by rw [hUV]; ring⟩
  refine ⟨hsq4, hsq3, ?_, ?_⟩
  · intro h5
    obtain ⟨k, hk⟩ := hsq4
    rw [hk] at h5 ⊢
    have hk5 : (5 : ℤ) ∣ k :=
      (Prime.dvd_of_dvd_pow (by norm_num) h5)
    obtain ⟨t, ht⟩ := hk5
    exact ⟨t ^ 2, by rw [ht]; ring⟩
  · intro h2
    obtain ⟨k, hk⟩ := hsq3
    rw [hk] at h2 ⊢
    have hk2 : (2 : ℤ) ∣ k :=
      (Prime.dvd_of_dvd_pow (by norm_num) h2)
    obtain ⟨t, ht⟩ := hk2
    exact ⟨t ^ 2, by rw [ht]; ring⟩
