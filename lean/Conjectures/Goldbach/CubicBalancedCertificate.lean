import Mathlib

theorem Conjectures.Goldbach.CubicBalancedCertificate : ∀ P : Polynomial ℤ, ∀ N n p q : ℕ, P.natDegree = 3 → 0 < P.leadingCoeff → 2 ≤ N → n ∈ Finset.Icc 1 N → Nat.Prime p → Nat.Prime q → 2 < P.eval (n : ℤ) → (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) → |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 → 1 ≤ n ∧ n ≤ N ∧ P ≠ 0 ∧ 0 < P.natDegree ∧ Odd p ∧ Odd q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ 6 ≤ p + q ∧ Even (p + q) ∧ (p + q) % 2 = 0 ∧ p < p + q ∧ q < p + q ∧ p + 3 ≤ p + q ∧ q + 3 ≤ p + q ∧ p ≤ 3 * q ∧ q ≤ 3 * p ∧ p + q ≤ 4 * p ∧ p + q ≤ 4 * q ∧ 4 * p ≤ 3 * (p + q) ∧ 4 * q ≤ 3 * (p + q) ∧ 2 * Nat.dist p q ≤ p + q ∧ (Nat.dist p q) ^ 3 ≤ (p + q) ^ 2 ∧ (Nat.dist p q) ^ 2 + 4 * p * q = (p + q) ^ 2 ∧ 4 * p * q ≤ (p + q) ^ 2 ∧ Even (Nat.dist p q) ∧ Nat.dist p q % 2 = 0 ∧ (p = q ∨ (¬ p ∣ q ∧ ¬ q ∣ p ∧ Nat.Coprime p q ∧ ¬ p ∣ p + q ∧ ¬ q ∣ p + q)) ∧ ((p % 4 = 1 ∧ q % 4 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3) ∨ (p % 4 = 1 ∧ q % 4 = 3) ∨ (p % 4 = 3 ∧ q % 4 = 1)) ∧ ((p + q) % 4 = 0 ∨ (p + q) % 4 = 2) ∧ (p % 3 = 0 → p = 3) ∧ (q % 3 = 0 → q = 3) ∧ |(2 : ℤ) * (p : ℤ) - 2 * P.eval (n : ℤ)| = |(p : ℤ) - (q : ℤ)| ∧ |(2 : ℤ) * (q : ℤ) - 2 * P.eval (n : ℤ)| = |(p : ℤ) - (q : ℤ)| ∧ |(2 : ℤ) * (p : ℤ) - 2 * P.eval (n : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 ∧ |(2 : ℤ) * (q : ℤ) - 2 * P.eval (n : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 ∧ (p : ℤ) < 2 * P.eval (n : ℤ) ∧ (q : ℤ) < 2 * P.eval (n : ℤ) ∧ 4 < 2 * P.eval (n : ℤ) := by
  intro P N n p q hdeg hlead hN hnmem hp hq hPgt hsum hbal
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnmem).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hnmem).2
  have hP3 : 3 ≤ P.eval (n : ℤ) := by omega
  obtain ⟨k, hkP, hk3⟩ : ∃ k : ℕ, P.eval (n : ℤ) = (k : ℤ) ∧ 3 ≤ k :=
    ⟨(P.eval (n : ℤ)).toNat, (Int.toNat_of_nonneg (by omega)).symm, by
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.eval (n : ℤ) by omega)
      omega⟩
  have hsum_nat : p + q = 2 * k := by
    have h := hsum
    rw [hkP] at h
    exact_mod_cast h
  have h6 : 6 ≤ p + q := by omega
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · rcases hq.eq_two_or_odd with rfl | hqmod <;> omega
    · exact h
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hpodd : Odd p := Nat.odd_iff.mpr hp2
  have hqodd : Odd q := Nat.odd_iff.mpr hq2
  have hp3le : 3 ≤ p := by have := hp.two_le; omega
  have hq3le : 3 ≤ q := by have := hq.two_le; omega
  have hbal' : |(p : ℤ) - (q : ℤ)| ^ 3 ≤ ((p : ℤ) + (q : ℤ)) ^ 2 := by
    rw [← hsum] at hbal
    exact hbal
  have hdist_cube : (Nat.dist p q) ^ 3 ≤ (p + q) ^ 2 := by
    rcases le_total p q with hpq | hqp
    · have hdist : Nat.dist p q = q - p := Nat.dist_eq_sub_of_le hpq
      have habs : |(p : ℤ) - (q : ℤ)| = ((q - p : ℕ) : ℤ) := by
        have hle : (p : ℤ) ≤ (q : ℤ) := by exact_mod_cast hpq
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        rw [Nat.cast_sub hpq]
        ring
      rw [hdist]
      have h := hbal'
      rw [habs] at h
      have hcast : (((q - p) ^ 3 : ℕ) : ℤ) ≤ (((p + q) ^ 2 : ℕ) : ℤ) := by
        push_cast
        push_cast at h
        exact h
      exact_mod_cast hcast
    · have hdist : Nat.dist p q = p - q := Nat.dist_eq_sub_of_le_right hqp
      have habs : |(p : ℤ) - (q : ℤ)| = ((p - q : ℕ) : ℤ) := by
        have hle : (q : ℤ) ≤ (p : ℤ) := by exact_mod_cast hqp
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        rw [Nat.cast_sub hqp]
      rw [hdist]
      have h := hbal'
      rw [habs] at h
      have hcast : (((p - q) ^ 3 : ℕ) : ℤ) ≤ (((p + q) ^ 2 : ℕ) : ℤ) := by
        push_cast
        push_cast at h
        exact h
      exact_mod_cast hcast
  have key : ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → (Nat.dist a b) ^ 3 ≤ (a + b) ^ 2 →
      a ≤ 3 * b ∧ b ≤ 3 * a ∧ 2 * Nat.dist a b ≤ a + b := by
    intro a b ha hb hcube
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
      have hdist : Nat.dist a (a + d) = d := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      rw [hdist] at hcube
      have hd : d ≤ 2 * a := by
        by_contra hcon
        push_neg at hcon
        have hcubez : (d : ℤ) ^ 3 ≤ (2 * (a : ℤ) + (d : ℤ)) ^ 2 := by
          have hcast : ((d ^ 3 : ℕ) : ℤ) ≤ (((a + (a + d)) ^ 2 : ℕ) : ℤ) := by
            exact_mod_cast hcube
          push_cast at hcast
          nlinarith [hcast]
        have hlt : 2 * (a : ℤ) + (d : ℤ) < 2 * (d : ℤ) := by
          have h : 2 * a + d < 2 * d := by omega
          exact_mod_cast h
        have hsq : (2 * (a : ℤ) + (d : ℤ)) ^ 2 < (2 * (d : ℤ)) ^ 2 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        have hd7 : (7 : ℤ) ≤ (d : ℤ) := by
          have h : 7 ≤ d := by omega
          exact_mod_cast h
        have hcube2 : (7 : ℤ) * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 3 := by
          have h := mul_le_mul_of_nonneg_right hd7 (sq_nonneg (d : ℤ))
          nlinarith [h]
        clear * - hcubez hsq hcube2
        nlinarith [hcubez, hsq, hcube2, sq_nonneg (d : ℤ)]
      refine ⟨by omega, by omega, by rw [hdist]; omega⟩
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = b + d := ⟨a - b, by omega⟩
      have hdist : Nat.dist (b + d) b = d := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hdist] at hcube
      have hd : d ≤ 2 * b := by
        by_contra hcon
        push_neg at hcon
        have hcubez : (d : ℤ) ^ 3 ≤ (2 * (b : ℤ) + (d : ℤ)) ^ 2 := by
          have hcast : ((d ^ 3 : ℕ) : ℤ) ≤ ((((b + d) + b) ^ 2 : ℕ) : ℤ) := by
            exact_mod_cast hcube
          push_cast at hcast
          nlinarith [hcast]
        have hlt : 2 * (b : ℤ) + (d : ℤ) < 2 * (d : ℤ) := by
          have h : 2 * b + d < 2 * d := by omega
          exact_mod_cast h
        have hsq : (2 * (b : ℤ) + (d : ℤ)) ^ 2 < (2 * (d : ℤ)) ^ 2 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        have hd7 : (7 : ℤ) ≤ (d : ℤ) := by
          have h : 7 ≤ d := by omega
          exact_mod_cast h
        have hcube2 : (7 : ℤ) * (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 3 := by
          have h := mul_le_mul_of_nonneg_right hd7 (sq_nonneg (d : ℤ))
          nlinarith [h]
        clear * - hcubez hsq hcube2
        nlinarith [hcubez, hsq, hcube2, sq_nonneg (d : ℤ)]
      refine ⟨by omega, by omega, by rw [hdist]; omega⟩
  obtain ⟨hp3q, hq3p, hdist2le⟩ := key p q hp3le hq3le hdist_cube
  have hident : (Nat.dist p q) ^ 2 + 4 * p * q = (p + q) ^ 2 := by
    rcases le_total p q with hpq | hqp
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, q = p + d := ⟨q - p, by omega⟩
      have hdist : Nat.dist p (p + d) = d := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      rw [hdist]
      ring
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = q + d := ⟨p - q, by omega⟩
      have hdist : Nat.dist (q + d) q = d := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hdist]
      ring
  have hdist_even : Even (Nat.dist p q) := by
    rcases le_total p q with hpq | hqp
    · rw [Nat.even_iff, Nat.dist_eq_sub_of_le hpq]
      clear * - hp2 hq2 hpq
      omega
    · rw [Nat.even_iff, Nat.dist_eq_sub_of_le_right hqp]
      clear * - hp2 hq2 hqp
      omega
  have hcop_or : p = q ∨ (¬ p ∣ q ∧ ¬ q ∣ p ∧ Nat.Coprime p q ∧
      ¬ p ∣ p + q ∧ ¬ q ∣ p + q) := by
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hqp' : ¬ q ∣ p := fun h => hpq (((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
      refine ⟨hpq', hqp', hp.coprime_iff_not_dvd.mpr hpq', ?_, ?_⟩
      · intro h
        have hsub := Nat.dvd_sub h (dvd_refl p)
        exact hpq' (by simpa using hsub)
      · intro h
        have hsub := Nat.dvd_sub h (dvd_refl q)
        exact hqp' (by simpa [add_comm] using hsub)
  have hpmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    omega
  have hqmod4 : q % 4 = 1 ∨ q % 4 = 3 := by
    have hlt : q % 4 < 4 := Nat.mod_lt q (by norm_num)
    omega
  have hmod4pair : (p % 4 = 1 ∧ q % 4 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3) ∨
      (p % 4 = 1 ∧ q % 4 = 3) ∨ (p % 4 = 3 ∧ q % 4 = 1) := by
    clear * - hpmod4 hqmod4
    rcases hpmod4 with h | h <;> rcases hqmod4 with h' | h' <;> tauto
  have hsum_mod4 : (p + q) % 4 = 0 ∨ (p + q) % 4 = 2 := by
    clear * - hpmod4 hqmod4
    rcases hpmod4 with h | h <;> rcases hqmod4 with h' | h' <;> omega
  have hpmod3 : p % 3 = 0 → p = 3 := by
    intro h
    have hdvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm
  have hqmod3 : q % 3 = 0 → q = 3 := by
    intro h
    have hdvd : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr h
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hdvd).symm
  have hcentral_p : |(2 : ℤ) * (p : ℤ) - 2 * P.eval (n : ℤ)| =
      |(p : ℤ) - (q : ℤ)| := by
    rw [← hsum]
    congr 1
    ring
  have hcentral_q : |(2 : ℤ) * (q : ℤ) - 2 * P.eval (n : ℤ)| =
      |(p : ℤ) - (q : ℤ)| := by
    rw [← hsum]
    have h : (2 : ℤ) * (q : ℤ) - ((p : ℤ) + (q : ℤ)) = (q : ℤ) - (p : ℤ) := by ring
    rw [h, abs_sub_comm]
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  refine ⟨hn1, hnN, hPne, by omega, hpodd, hqodd, hp3le, hq3le, hp2, hq2, h6,
    ⟨k, by omega⟩, by omega, by omega, by omega, by omega, by omega,
    hp3q, hq3p, by omega, by omega, by omega, by omega, hdist2le,
    hdist_cube, hident, by omega, hdist_even, Nat.even_iff.mp hdist_even, hcop_or,
    hmod4pair, hsum_mod4, hpmod3, hqmod3, hcentral_p, hcentral_q,
    by rw [hcentral_p]; exact hbal, by rw [hcentral_q]; exact hbal,
    by
      rw [← hsum]
      have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
      linarith,
    by
      rw [← hsum]
      have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      linarith,
    by omega⟩
