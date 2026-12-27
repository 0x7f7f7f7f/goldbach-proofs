import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicBlockingClass : ((∀ t ℓ b : ℕ, 0 < t → Nat.Prime ℓ → 2 ≤ b → ℓ ∣ 2 ^ (6 * t - 1) + 1 → ℓ ∣ 3 ^ b + 2 → ∃ m d : ℕ, 0 < m ∧ (∀ b' : ℕ, ℓ ∣ 3 ^ b' + 2 ↔ b' % m = b % m) ∧ (3 : ZMod ℓ) ^ m = 1 ∧ (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧ d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ∣ m ∧ 2 * d ∣ ℓ - 1 ∧ m ∣ ℓ - 1 ∧ (2 : ZMod ℓ) ^ d = -1) ∧ (∀ t ℓ b : ℕ, 0 < t → Nat.Prime ℓ → 2 ≤ b → ℓ ∣ 2 ^ (6 * t - 1) + 1 → ℓ ∣ 2 * 3 ^ b + 1 → ∃ m d : ℕ, 0 < m ∧ (∀ b' : ℕ, ℓ ∣ 2 * 3 ^ b' + 1 ↔ b' % m = b % m) ∧ (3 : ZMod ℓ) ^ m = 1 ∧ (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧ d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ∣ m ∧ 2 * d ∣ ℓ - 1 ∧ m ∣ ℓ - 1 ∧ (2 : ZMod ℓ) ^ d = -1)) := by
  have key : ∀ t ℓ b : ℕ, 0 < t → Nat.Prime ℓ → ℓ ≠ 2 → ℓ ≠ 3 →
      ℓ ∣ 2 ^ (6 * t - 1) + 1 →
      ∀ u2 u3 c : (ZMod ℓ)ˣ, (u2 : ZMod ℓ) = 2 → (u3 : ZMod ℓ) = 3 →
        u3 ^ b = c →
        (c ^ 2 = u2 ^ 2 ∨ c ^ 2 = (u2 ^ 2)⁻¹) →
        ∃ m d : ℕ, 0 < m ∧ (∀ b' : ℕ, u3 ^ b' = c ↔ b' % m = b % m) ∧
          (3 : ZMod ℓ) ^ m = 1 ∧
          (∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f) ∧ 0 < d ∧ 5 ≤ d ∧
          d ∣ 6 * t - 1 ∧ Odd ((6 * t - 1) / d) ∧ d ∣ m ∧ 2 * d ∣ ℓ - 1 ∧
          m ∣ ℓ - 1 ∧ (2 : ZMod ℓ) ^ d = -1 := by
    intro t ℓ b ht hp hℓ2 hℓ3 hM u2 u3 c hu2coe hu3coe hcb hc2
    haveI : NeZero ℓ := ⟨by have := hp.two_le; omega⟩
    haveI : Fact ℓ.Prime := ⟨hp⟩
    set m := orderOf u3 with hm
    have hmpos : 0 < m := orderOf_pos u3
    have hclass : ∀ b' : ℕ, u3 ^ b' = c ↔ b' % m = b % m := by
      intro b'
      constructor
      · intro hb'
        have h1 : u3 ^ (b' % m) = u3 ^ (b % m) := by
          rw [pow_mod_orderOf, pow_mod_orderOf, hb', hcb]
        have h2 : ∀ r s : ℕ, r < m → s < m → u3 ^ r = u3 ^ s → r = s := by
          intro r s hr hs hrs
          rcases le_total r s with hle | hle
          · have h3 : u3 ^ (s - r) = 1 := by
              have h4 : u3 ^ s = u3 ^ r * u3 ^ (s - r) := by
                rw [← pow_add]
                congr 1
                omega
              rw [← hrs] at h4
              exact mul_left_cancel (a := u3 ^ r) (by simpa using h4.symm)
            have h5 : m ∣ s - r := orderOf_dvd_of_pow_eq_one h3
            have h6 : s - r = 0 := by
              rcases Nat.eq_zero_or_pos (s - r) with h | h
              · exact h
              · have := Nat.le_of_dvd h h5
                omega
            omega
          · have h3 : u3 ^ (r - s) = 1 := by
              have h4 : u3 ^ r = u3 ^ s * u3 ^ (r - s) := by
                rw [← pow_add]
                congr 1
                omega
              rw [hrs] at h4
              exact mul_left_cancel (a := u3 ^ s) (by simpa using h4.symm)
            have h5 : m ∣ r - s := orderOf_dvd_of_pow_eq_one h3
            have h6 : r - s = 0 := by
              rcases Nat.eq_zero_or_pos (r - s) with h | h
              · exact h
              · have := Nat.le_of_dvd h h5
                omega
            omega
        exact h2 (b' % m) (b % m) (Nat.mod_lt b' hmpos) (Nat.mod_lt b hmpos) h1
      · intro hb'
        rw [← pow_mod_orderOf u3 b', hb', pow_mod_orderOf, hcb]
    have h3m : (3 : ZMod ℓ) ^ m = 1 := by
      have h := pow_orderOf_eq_one u3
      have h2 : ((u3 ^ m : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by rw [h]; simp
      simpa [hu3coe] using h2
    have hmin : ∀ f : ℕ, (3 : ZMod ℓ) ^ f = 1 → m ∣ f := by
      intro f hf
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [hu3coe]
      exact hf
    have hcm : c ^ m = 1 := by
      rw [← hcb, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hc2m : c ^ (2 * m) = 1 := by rw [mul_comm 2 m, pow_mul, hcm, one_pow]
    have hu2m : u2 ^ (2 * m) = 1 := by
      have h1 : (c ^ 2) ^ m = 1 := by rw [← pow_mul]; exact hc2m
      rcases hc2 with h | h
      · rw [h] at h1
        rwa [← pow_mul] at h1
      · rw [h, ← inv_pow] at h1
        have h2 : (u2 ^ 2) ^ m = 1 := inv_eq_one.mp h1
        rwa [← pow_mul] at h2
    set o := orderOf u2 with ho
    have hopos : 0 < o := orderOf_pos u2
    have hNpos : 0 < 6 * t - 1 := by omega
    have hu2N : u2 ^ (6 * t - 1) = -1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, hu2coe, Units.val_neg, Units.val_one]
      obtain ⟨k, hk⟩ := hM
      have hcast : ((2 ^ (6 * t - 1) + 1 : ℕ) : ZMod ℓ) = 0 := by
        rw [hk]; simp
      push_cast at hcast
      linear_combination hcast
    have ho_dvd : o ∣ 2 * (6 * t - 1) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm 2 (6 * t - 1), pow_mul, hu2N]
      simp
    have ho_not_dvd : ¬ o ∣ 6 * t - 1 := by
      intro h
      have h1 : u2 ^ (6 * t - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hu2N] at h1
      have h2 : ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by rw [h1]; simp
      simp only [Units.val_neg, Units.val_one] at h2
      have h3 : ((2 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        linear_combination -h2
      have h4 : ℓ ∣ 2 := (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).mp h3
      exact hℓ2 (by have hle := Nat.le_of_dvd (by norm_num) h4; have hge := hp.two_le; omega)
    have ho_even : Even o := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hcop : Nat.Coprime o 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by
          intro h
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨j, hj⟩ := h
          omega)
      exact ho_not_dvd (hcop.dvd_of_dvd_mul_left ho_dvd)
    obtain ⟨d, hd⟩ := ho_even
    have hdpos : 0 < d := by omega
    have hd_dvd : d ∣ 6 * t - 1 := by
      have h : 2 * d ∣ 2 * (6 * t - 1) := by
        have := ho_dvd
        rw [hd] at this
        convert this using 1 <;> ring
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
    have hquot_odd : Odd ((6 * t - 1) / d) := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨k, hk⟩ := hnot
      apply ho_not_dvd
      use k
      have h1 : 6 * t - 1 = d * ((6 * t - 1) / d) := (Nat.mul_div_cancel' hd_dvd).symm
      rw [h1, hk, hd]
      ring
    have hd_dvd_m : d ∣ m := by
      have h1 : o ∣ 2 * m := orderOf_dvd_of_pow_eq_one hu2m
      rw [hd] at h1
      have h2 : d + d ∣ 2 * m := h1
      have h3 : 2 * d ∣ 2 * m := by convert h2 using 1; ring
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
    have h2d_dvd : 2 * d ∣ ℓ - 1 := by
      have h1 : orderOf u2 ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
      rw [← ho, hd] at h1
      have h2 : d + d ∣ ℓ - 1 := h1
      convert h2 using 1
      ring
    have hm_dvd : m ∣ ℓ - 1 := by
      have h1 : orderOf u3 ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
      exact h1
    have h2d : (2 : ZMod ℓ) ^ d = -1 := by
      have h1 : u2 ^ d = -1 := by
        have hsq : (u2 ^ d) ^ 2 = 1 := by
          rw [← pow_mul]
          have hdo : d * 2 = o := by omega
          rw [hdo]
          exact pow_orderOf_eq_one u2
        have hne : u2 ^ d ≠ 1 := by
          intro h
          apply ho_not_dvd
          obtain ⟨k, hk⟩ := hd_dvd
          have h2 : u2 ^ (6 * t - 1) = 1 := by
            rw [hk, pow_mul, h, one_pow]
          rw [hu2N] at h2
          have h3 : ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by rw [h2]; simp
          simp only [Units.val_neg, Units.val_one] at h3
          have h4 : ((2 : ℕ) : ZMod ℓ) = 0 := by
            push_cast
            linear_combination -h3
          have h5 : ℓ ∣ 2 := (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).mp h4
          exact (hℓ2 (by have hle := Nat.le_of_dvd (by norm_num) h5; have hge := hp.two_le; omega)).elim
        have h3 : u2 ^ d = 1 ∨ u2 ^ d = -1 := by
          have h4 : (((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) * (((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) + 1) = 0 := by
            have h5 : ((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) ^ 2 = 1 := by
              have := congrArg (fun x : (ZMod ℓ)ˣ => (x : ZMod ℓ)) hsq
              simpa using this
            have h6 : ((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) ^ 2 - 1 = 0 := by
              rw [h5]; simp
            have h7 : (((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) - 1) *
                (((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) + 1) = 0 := by
              linear_combination h6
            exact h7
          rcases mul_eq_zero.mp h4 with h5 | h5
          · left
            apply Units.ext
            have h6 : ((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
              linear_combination h5
            simpa using h6
          · right
            apply Units.ext
            have h6 : ((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) = -1 := by
              linear_combination h5
            simpa using h6
        rcases h3 with h | h
        · exact absurd h hne
        · exact h
      have h2 : ((u2 ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) = -1 := by rw [h1]; simp
      simpa [hu2coe] using h2
    have hd5 : 5 ≤ d := by
      have hNodd : Odd (6 * t - 1) := ⟨3 * t - 1, by omega⟩
      have hdodd : Odd d := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨r, hr⟩ := hnot
        obtain ⟨k, hk⟩ := hd_dvd
        have heven : Even (6 * t - 1) := ⟨r * k, by rw [hk, hr]; ring⟩
        exact Nat.not_even_iff_odd.mpr hNodd heven
      obtain ⟨k, hk⟩ := hdodd
      have hd1 : d ≠ 1 := by
        intro h
        rw [h] at h2d
        simp only [pow_one] at h2d
        have h3 : ((3 : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          linear_combination h2d
        have h4 : ℓ ∣ 3 := (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 3).mp h3
        exact hℓ3 (by have hle := Nat.le_of_dvd (by norm_num) h4; have hge := hp.two_le; omega)
      have hd3 : d ≠ 3 := by
        intro h
        rw [h] at hd_dvd
        obtain ⟨j, hj⟩ := hd_dvd
        omega
      omega
    exact ⟨m, d, hmpos, hclass, h3m, hmin, hdpos, hd5, hd_dvd, hquot_odd, hd_dvd_m, h2d_dvd, hm_dvd, h2d⟩
  constructor
  · intro t ℓ b ht hp hb hM hAb
    have hℓ2 : ℓ ≠ 2 := by
      intro h
      rw [h] at hAb
      obtain ⟨k, hk⟩ := hAb
      have hodd : Odd (3 ^ b + 2) := by
        have : Odd (3 ^ b) := Odd.pow (by norm_num)
        obtain ⟨r, hr⟩ := this
        exact ⟨r + 1, by omega⟩
      obtain ⟨r, hr⟩ := hodd
      omega
    have hℓ3 : ℓ ≠ 3 := by
      intro h
      rw [h] at hAb
      obtain ⟨k, hk⟩ := hAb
      have h1 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      obtain ⟨j, hj⟩ := h1
      omega
    haveI : NeZero ℓ := ⟨by have := hp.two_le; omega⟩
    set u2 : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 2 (by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hℓ2 (by have hle := Nat.le_of_dvd (by norm_num) h; have hge := hp.two_le; omega)) with hu2
    set u3 : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 3 (by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hℓ3 (by have hle := Nat.le_of_dvd (by norm_num) h; have hge := hp.two_le; omega)) with hu3
    have hu2coe : (u2 : ZMod ℓ) = 2 := by simp [hu2]
    have hu3coe : (u3 : ZMod ℓ) = 3 := by simp [hu3]
    have hiff : ∀ x : ℕ, ℓ ∣ 3 ^ x + 2 ↔ u3 ^ x = -u2 := by
      intro x
      constructor
      · intro hx
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, hu3coe, Units.val_neg, hu2coe]
        obtain ⟨k, hk⟩ := hx
        have h1 : ((3 ^ x + 2 : ℕ) : ZMod ℓ) = 0 := by rw [hk]; simp
        push_cast at h1
        linear_combination h1
      · intro hx
        have h1 : (3 : ZMod ℓ) ^ x = -2 := by
          have h2 := congrArg (fun y : (ZMod ℓ)ˣ => (y : ZMod ℓ)) hx
          simpa [hu3coe, hu2coe] using h2
        have h3 : ((3 ^ x + 2 : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          linear_combination h1
        exact (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ (3 ^ x + 2)).mp h3
    obtain ⟨m, d, hmpos, hclass, h3m, hmin, hdpos, hd5, hd_dvd, hquot_odd, hd_dvd_m,
      h2d_dvd, hm_dvd, h2d⟩ :=
      key t ℓ b ht hp hℓ2 hℓ3 hM u2 u3 (-u2) hu2coe hu3coe ((hiff b).mp hAb)
        (Or.inl (by simp [pow_two, neg_mul_neg]))
    exact ⟨m, d, hmpos, fun b' => (hiff b').trans (hclass b'), h3m, hmin, hdpos, hd5,
      hd_dvd, hquot_odd, hd_dvd_m, h2d_dvd, hm_dvd, h2d⟩
  · intro t ℓ b ht hp hb hM hBb
    have hℓ2 : ℓ ≠ 2 := by
      intro h
      rw [h] at hBb
      obtain ⟨k, hk⟩ := hBb
      omega
    have hℓ3 : ℓ ≠ 3 := by
      intro h
      rw [h] at hBb
      obtain ⟨k, hk⟩ := hBb
      have h1 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      obtain ⟨j, hj⟩ := h1
      omega
    haveI : NeZero ℓ := ⟨by have := hp.two_le; omega⟩
    set u2 : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 2 (by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hℓ2 (by have hle := Nat.le_of_dvd (by norm_num) h; have hge := hp.two_le; omega)) with hu2
    set u3 : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 3 (by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact hℓ3 (by have hle := Nat.le_of_dvd (by norm_num) h; have hge := hp.two_le; omega)) with hu3
    have hu2coe : (u2 : ZMod ℓ) = 2 := by simp [hu2]
    have hu3coe : (u3 : ZMod ℓ) = 3 := by simp [hu3]
    have hiff : ∀ x : ℕ, ℓ ∣ 2 * 3 ^ x + 1 ↔ u3 ^ x = -(u2⁻¹) := by
      intro x
      constructor
      · intro hx
        have h1 : u2 * u3 ^ x = -1 := by
          apply Units.ext
          simp only [Units.val_mul, hu2coe, Units.val_pow_eq_pow_val, hu3coe,
            Units.val_neg, Units.val_one]
          obtain ⟨k, hk⟩ := hx
          have h2 : ((2 * 3 ^ x + 1 : ℕ) : ZMod ℓ) = 0 := by rw [hk]; simp
          push_cast at h2
          linear_combination h2
        calc u3 ^ x = u2⁻¹ * (u2 * u3 ^ x) := by group
          _ = -(u2⁻¹) := by rw [h1]; simp
      · intro hx
        have h1 : u2 * u3 ^ x = -1 := by
          rw [hx]
          simp
        have h2 : (2 : ZMod ℓ) * (3 : ZMod ℓ) ^ x = -1 := by
          have h3 := congrArg (fun y : (ZMod ℓ)ˣ => (y : ZMod ℓ)) h1
          simpa [hu2coe, hu3coe] using h3
        have h4 : ((2 * 3 ^ x + 1 : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          linear_combination h2
        exact (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ (2 * 3 ^ x + 1)).mp h4
    obtain ⟨m, d, hmpos, hclass, h3m, hmin, hdpos, hd5, hd_dvd, hquot_odd, hd_dvd_m,
      h2d_dvd, hm_dvd, h2d⟩ :=
      key t ℓ b ht hp hℓ2 hℓ3 hM u2 u3 (-(u2⁻¹)) hu2coe hu3coe ((hiff b).mp hBb)
        (Or.inr (by simp [pow_two, neg_mul_neg, mul_inv_rev]))
    exact ⟨m, d, hmpos, fun b' => (hiff b').trans (hclass b'), h3m, hmin, hdpos, hd5,
      hd_dvd, hquot_odd, hd_dvd_m, h2d_dvd, hm_dvd, h2d⟩
