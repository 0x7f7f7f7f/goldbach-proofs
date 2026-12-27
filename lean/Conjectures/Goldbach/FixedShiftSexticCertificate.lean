import Mathlib

theorem Conjectures.Goldbach.FixedShiftSexticCertificate : ∀ N n p q : ℕ, N ≤ n → 2 ≤ N → Nat.Prime p → Nat.Prime q → p + q = 2 * n ^ 6 → Odd p ∧ Odd q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ≠ n ^ 6 ∧ q ≠ n ^ 6 ∧ ¬ p ∣ n ∧ ¬ q ∣ n ∧ ¬ p ∣ q ∧ ¬ q ∣ p ∧ Nat.Coprime p n ∧ Nat.Coprime q n ∧ Nat.Coprime p q ∧ Nat.Coprime p (2 * n ^ 6) ∧ Nat.Coprime q (2 * n ^ 6) ∧ 64 ≤ n ^ 6 ∧ 128 ≤ p + q ∧ p < 2 * n ^ 6 ∧ q < 2 * n ^ 6 ∧ p + 3 ≤ 2 * n ^ 6 ∧ q + 3 ≤ 2 * n ^ 6 ∧ ((p ≤ n ^ 6 ∧ n ^ 6 ≤ q) ∨ (q ≤ n ^ 6 ∧ n ^ 6 ≤ p)) ∧ ((p + q) % 6 = 0 ∨ (p + q) % 6 = 2) ∧ ((p + q) % 8 = 0 ∨ (p + q) % 8 = 2) ∧ ((p + q) % 9 = 0 ∨ (p + q) % 9 = 2) ∧ ((p + q) % 7 = 0 ∨ (p + q) % 7 = 2) ∧ ((p + q) % 13 = 0 ∨ (p + q) % 13 = 2 ∨ (p + q) % 13 = 11) ∧ (n ^ 6 % 7 = 0 ∨ n ^ 6 % 7 = 1) ∧ (n ^ 6 % 9 = 0 ∨ n ^ 6 % 9 = 1) ∧ (n ^ 6 % 13 = 0 ∨ n ^ 6 % 13 = 1 ∨ n ^ 6 % 13 = 12) ∧ ((p % 3 = 1 ∧ q % 3 = 1) ∨ (p % 3 = 0 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 0) ∨ (p % 3 = 1 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 1)) ∧ ((Even n ∧ p % 4 ≠ q % 4) ∨ (Odd n ∧ p % 4 = q % 4)) ∧ p % 2 = 1 ∧ q % 2 = 1 := by
  intro N n p q hNn hN hp hq hsum
  have hn2 : 2 ≤ n := le_trans hN hNn
  have h64 : 64 ≤ n ^ 6 := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ n ^ 6 := pow_le_pow_left₀ (by norm_num) hn2 6
  have h128 : 128 ≤ p + q := by omega
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · rcases hq.eq_two_or_odd with rfl | hqmod
      · omega
      · omega
    · exact h
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hpodd : Odd p := Nat.odd_iff.mpr hp2
  have hqodd : Odd q := Nat.odd_iff.mpr hq2
  have hp3le : 3 ≤ p := by have := hp.two_le; omega
  have hq3le : 3 ≤ q := by have := hq.two_le; omega
  have hnlt : n < n ^ 6 := by
    have h5 : 32 ≤ n ^ 5 := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ n ^ 5 := pow_le_pow_left₀ (by norm_num) hn2 5
    have hsplit : n ^ 6 = n * n ^ 5 := by ring
    nlinarith
  have hpne6 : p ≠ n ^ 6 := by
    intro h
    have hdvd : n ∣ p := h ▸ dvd_pow_self n (by norm_num : 6 ≠ 0)
    rcases hp.eq_one_or_self_of_dvd n hdvd with h1 | hself
    · omega
    · omega
  have hqne6 : q ≠ n ^ 6 := by
    intro h
    have hdvd : n ∣ q := h ▸ dvd_pow_self n (by norm_num : 6 ≠ 0)
    rcases hq.eq_one_or_self_of_dvd n hdvd with h1 | hself
    · omega
    · omega
  have hpneq : p ≠ q := by
    intro h
    apply hpne6
    omega
  have hpn : ¬ p ∣ n := by
    intro h
    have h1 : p ∣ 2 * n ^ 6 :=
      dvd_mul_of_dvd_right (dvd_trans h (dvd_pow_self n (by norm_num : 6 ≠ 0))) 2
    rw [← hsum] at h1
    have h2 : p ∣ q := by
      have hsub := Nat.dvd_sub h1 (dvd_refl p)
      simpa using hsub
    exact hpneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2)
  have hqn : ¬ q ∣ n := by
    intro h
    have h1 : q ∣ 2 * n ^ 6 :=
      dvd_mul_of_dvd_right (dvd_trans h (dvd_pow_self n (by norm_num : 6 ≠ 0))) 2
    rw [← hsum] at h1
    have h2 : q ∣ p := by
      have h3 : q ∣ q + p := by rwa [add_comm] at h1
      have hsub := Nat.dvd_sub h3 (dvd_refl q)
      simpa using hsub
    exact hpneq (((Nat.prime_dvd_prime_iff_eq hq hp).mp h2).symm)
  have hpq : ¬ p ∣ q := fun h => hpneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqp : ¬ q ∣ p := fun h => hpneq (((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
  have hcop_pn : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hpn
  have hcop_qn : Nat.Coprime q n := hq.coprime_iff_not_dvd.mpr hqn
  have hcop_pq : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
  have hcop_p6 : Nat.Coprime p (2 * n ^ 6) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h2 | h6
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
      omega
    · exact hpn (hp.dvd_of_dvd_pow h6)
  have hcop_q6 : Nat.Coprime q (2 * n ^ 6) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    rcases hq.dvd_mul.mp h with h2 | h6
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      omega
    · exact hqn (hq.dvd_of_dvd_pow h6)
  have hmod7 : n ^ 6 % 7 = 0 ∨ n ^ 6 % 7 = 1 := by
    have hlt : n % 7 < 7 := Nat.mod_lt n (by norm_num)
    have hcases : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
        n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;>
      rw [Nat.pow_mod, h] <;> norm_num
  have hmod9 : n ^ 6 % 9 = 0 ∨ n ^ 6 % 9 = 1 := by
    have hlt : n % 9 < 9 := Nat.mod_lt n (by norm_num)
    have hcases : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨
        n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h <;>
      rw [Nat.pow_mod, h] <;> norm_num
  have hmod13 : n ^ 6 % 13 = 0 ∨ n ^ 6 % 13 = 1 ∨ n ^ 6 % 13 = 12 := by
    have hlt : n % 13 < 13 := Nat.mod_lt n (by norm_num)
    have hcases : n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 2 ∨ n % 13 = 3 ∨
        n % 13 = 4 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨ n % 13 = 8 ∨
        n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 11 ∨ n % 13 = 12 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [Nat.pow_mod, h] <;> norm_num
  have hmod8 : n ^ 6 % 8 = 0 ∨ n ^ 6 % 8 = 1 := by
    have hlt : n % 8 < 8 := Nat.mod_lt n (by norm_num)
    have hcases : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;>
      rw [Nat.pow_mod, h] <;> norm_num
  have hmod3 : n ^ 6 % 3 = 0 ∨ n ^ 6 % 3 = 1 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hmod4link : (n % 2 = 0 ∧ n ^ 6 % 4 = 0) ∨ (n % 2 = 1 ∧ n ^ 6 % 4 = 1) := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;>
      rw [Nat.pow_mod, h] <;> clear * - h <;> omega
  have hpmod3 : p % 3 ≠ 0 ∨ p = 3 := by
    by_cases h : p % 3 = 0
    · right
      have hdvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
      exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm
    · left; exact h
  have hqmod3 : q % 3 ≠ 0 ∨ q = 3 := by
    by_cases h : q % 3 = 0
    · right
      have hdvd : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr h
      exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hdvd).symm
    · left; exact h
  have hpair4 : (Even n ∧ p % 4 ≠ q % 4) ∨ (Odd n ∧ p % 4 = q % 4) := by
    rcases hmod4link with ⟨hnpar, hn4⟩ | ⟨hnpar, hn4⟩
    · left
      refine ⟨Nat.even_iff.mpr hnpar, ?_⟩
      clear * - hsum hn4 hp2 hq2
      omega
    · right
      refine ⟨Nat.odd_iff.mpr hnpar, ?_⟩
      clear * - hsum hn4 hp2 hq2
      omega
  have hplt : p < 2 * n ^ 6 := by clear * - hsum hq3le; omega
  have hqlt : q < 2 * n ^ 6 := by clear * - hsum hp3le; omega
  have hp3lt : p + 3 ≤ 2 * n ^ 6 := by clear * - hsum hq3le; omega
  have hq3lt : q + 3 ≤ 2 * n ^ 6 := by clear * - hsum hp3le; omega
  have hbal : (p ≤ n ^ 6 ∧ n ^ 6 ≤ q) ∨ (q ≤ n ^ 6 ∧ n ^ 6 ≤ p) := by
    clear * - hsum; omega
  have hsum6 : (p + q) % 6 = 0 ∨ (p + q) % 6 = 2 := by
    clear * - hsum hmod3; omega
  have hsum8 : (p + q) % 8 = 0 ∨ (p + q) % 8 = 2 := by
    clear * - hsum hmod8; omega
  have hsum9 : (p + q) % 9 = 0 ∨ (p + q) % 9 = 2 := by
    clear * - hsum hmod9; omega
  have hsum7 : (p + q) % 7 = 0 ∨ (p + q) % 7 = 2 := by
    clear * - hsum hmod7; omega
  have hsum13 : (p + q) % 13 = 0 ∨ (p + q) % 13 = 2 ∨ (p + q) % 13 = 11 := by
    clear * - hsum hmod13; omega
  have hmod3pair : (p % 3 = 1 ∧ q % 3 = 1) ∨ (p % 3 = 0 ∧ q % 3 = 2) ∨
      (p % 3 = 2 ∧ q % 3 = 0) ∨ (p % 3 = 1 ∧ q % 3 = 2) ∨
      (p % 3 = 2 ∧ q % 3 = 1) := by
    clear * - hsum hmod3 hpmod3 hqmod3 h128; omega
  refine ⟨hpodd, hqodd, hp3le, hq3le, hpneq, hpne6, hqne6, hpn, hqn, hpq, hqp,
    hcop_pn, hcop_qn, hcop_pq, hcop_p6, hcop_q6, h64, h128, hplt, hqlt,
    hp3lt, hq3lt, hbal, hsum6, hsum8, hsum9, hsum7, hsum13,
    hmod7, hmod9, hmod13, hmod3pair, hpair4, hp2, hq2⟩
