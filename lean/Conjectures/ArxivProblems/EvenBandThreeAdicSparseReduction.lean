import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicSparseReduction : (∀ t a : ℕ, 0 < t → 2 ≤ a → 2 * 3 ^ a + 1 < 2 ^ (6 * t) → ((t % 3 ^ (a - 1) = 3 ^ (a - 2) ∧ Nat.Coprime (3 ^ a + 2) (2 ^ (6 * t) + 2)) ∨ (t % 3 ^ (a - 1) = 2 * 3 ^ (a - 2) ∧ Nat.Coprime (2 * 3 ^ a + 1) (2 ^ (6 * t) + 2))) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
  haveI hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  -- Lucas: C(3^b * m, 3^b) ≡ m (mod 3)
  have hpowchoose : ∀ b m : ℕ, Nat.choose (3 ^ b * m) (3 ^ b) % 3 = m % 3 := by
    intro b
    induction b with
    | zero => intro m; simp
    | succ b ih =>
      intro m
      have e1 : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
      have e2 : 3 ^ (b + 1) = 3 * 3 ^ b := by ring
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 * (3 ^ b * m)) (k := 3 * 3 ^ b)
      rw [e1, e2]
      unfold Nat.ModEq at h
      simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),
        Nat.choose_self, one_mul] at h
      rw [h, ih]
  -- Lucas: C(3^b * m, 2 * 3^b) ≡ C(m, 2) (mod 3)
  have hpowchoose2 : ∀ b m : ℕ, Nat.choose (3 ^ b * m) (2 * 3 ^ b) % 3 = Nat.choose m 2 % 3 := by
    intro b
    induction b with
    | zero => intro m; simp
    | succ b ih =>
      intro m
      have e1 : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
      have e2 : 2 * 3 ^ (b + 1) = 3 * (2 * 3 ^ b) := by ring
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 * (3 ^ b * m)) (k := 3 * (2 * 3 ^ b))
      rw [e1, e2]
      unfold Nat.ModEq at h
      simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),
        Nat.choose_self, one_mul] at h
      rw [h, ih]
  -- digit_a = 1 case: C(2 + 3^a * m, 3^a + 1) ≡ 2m (mod 3)
  have hA : ∀ a m : ℕ, 1 ≤ a → Nat.choose (2 + 3 ^ a * m) (3 ^ a + 1) % 3 = (2 * m) % 3 := by
    intro a m ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
      (n := 2 + 3 ^ (b + 1) * m) (k := 3 ^ (b + 1) + 1)
    unfold Nat.ModEq at h
    have hnmod : (2 + 3 ^ (b + 1) * m) % 3 = 2 := by
      have hd : 3 ∣ 3 ^ (b + 1) * m := by
        apply dvd_mul_of_dvd_left
        exact dvd_pow_self 3 (by omega)
      omega
    have hndiv : (2 + 3 ^ (b + 1) * m) / 3 = 3 ^ b * m := by
      have e : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
      omega
    have hkmod : (3 ^ (b + 1) + 1) % 3 = 1 := by
      have hd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
      omega
    have hkdiv : (3 ^ (b + 1) + 1) / 3 = 3 ^ b := by
      have e : 3 ^ (b + 1) = 3 * 3 ^ b := by ring
      omega
    rw [hnmod, hndiv, hkmod, hkdiv] at h
    have hc : Nat.choose 2 1 = 2 := by decide
    rw [hc, Nat.mul_mod, hpowchoose] at h
    calc Nat.choose (2 + 3 ^ (b + 1) * m) (3 ^ (b + 1) + 1) % 3
        = ((2 % 3) * (m % 3)) % 3 := h
      _ = (2 * m) % 3 := (Nat.mul_mod 2 m 3).symm
  -- digit_a = 2 case: C(2 + 3^a * m, 2 * 3^a) ≡ 1 (mod 3) when m ≡ 2 (mod 3)
  have hB : ∀ a m : ℕ, 1 ≤ a → m % 3 = 2 →
      Nat.choose (2 + 3 ^ a * m) (2 * 3 ^ a) % 3 = 1 := by
    intro a m ha hm
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
      (n := 2 + 3 ^ (b + 1) * m) (k := 2 * 3 ^ (b + 1))
    unfold Nat.ModEq at h
    have hnmod : (2 + 3 ^ (b + 1) * m) % 3 = 2 := by
      have hd : 3 ∣ 3 ^ (b + 1) * m := by
        apply dvd_mul_of_dvd_left
        exact dvd_pow_self 3 (by omega)
      omega
    have hndiv : (2 + 3 ^ (b + 1) * m) / 3 = 3 ^ b * m := by
      have e : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
      omega
    have hkmod : (2 * 3 ^ (b + 1)) % 3 = 0 := by
      have hd : 3 ∣ 2 * 3 ^ (b + 1) := by
        apply dvd_mul_of_dvd_right
        exact dvd_pow_self 3 (by omega)
      omega
    have hkdiv : (2 * 3 ^ (b + 1)) / 3 = 2 * 3 ^ b := by
      have e : 2 * 3 ^ (b + 1) = 3 * (2 * 3 ^ b) := by ring
      omega
    rw [hnmod, hndiv, hkmod, hkdiv] at h
    simp only [Nat.choose_zero_right, one_mul] at h
    rw [h, hpowchoose2]
    have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
      (n := m) (k := 2)
    unfold Nat.ModEq at h2
    rw [hm] at h2
    norm_num at h2
    exact h2
  -- LTE digit: 64^(3^b) = 1 + 3^(b+2) (mod 3^(b+3))
  have hbase : ∀ b : ℕ, ∃ q : ℕ, 64 ^ (3 ^ b) = 1 + 9 * 3 ^ b + 27 * 3 ^ b * q := by
    intro b
    induction b with
    | zero => exact ⟨2, by norm_num⟩
    | succ b ih =>
      obtain ⟨q, hq⟩ := ih
      have hexp : 64 ^ (3 ^ (b + 1)) = (64 ^ (3 ^ b)) ^ 3 := by
        rw [pow_succ, pow_mul]
      refine ⟨q + 3 * 3 ^ b * (1 + 3 * q) ^ 2 + 9 * (3 ^ b) ^ 2 * (1 + 3 * q) ^ 3, ?_⟩
      rw [hexp, hq]
      have e1 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
      rw [e1]
      ring
  -- binomial tail: (1 + y)^e = 1 + e*y + y^2 * Q
  have htail : ∀ e y : ℕ, ∃ Q : ℕ, (1 + y) ^ e = 1 + e * y + y ^ 2 * Q := by
    intro e
    induction e with
    | zero => intro y; exact ⟨0, by simp⟩
    | succ e ih =>
      intro y
      obtain ⟨Q, hQ⟩ := ih y
      refine ⟨e + Q + Q * y, ?_⟩
      rw [pow_succ, hQ]
      ring
  -- digit_a(N) = c when t = 3^(a-2) * (3s + c), c ∈ {1, 2}, a = b + 2
  have hdigit : ∀ b c s t : ℕ, c = 1 ∨ c = 2 → t = 3 ^ b * (3 * s + c) →
      ∃ m : ℕ, 64 ^ t = 3 ^ (b + 2) * m + 1 ∧ m % 3 = c := by
    intro b c s t hc ht
    obtain ⟨q, hq⟩ := hbase b
    obtain ⟨Q, hQ⟩ := htail (3 * s + c) (9 * 3 ^ b * (1 + 3 * q))
    refine ⟨c + 3 * (s + (3 * s + c) * q + 3 * 3 ^ b * (1 + 3 * q) ^ 2 * Q), ?_, ?_⟩
    · have hpow : 64 ^ t = (64 ^ (3 ^ b)) ^ (3 * s + c) := by
        rw [ht, pow_mul]
      have hbase' : 64 ^ (3 ^ b) = 1 + 9 * 3 ^ b * (1 + 3 * q) := by
        rw [hq]; ring
      rw [hpow, hbase', hQ]
      have e2 : (3 : ℕ) ^ (b + 2) = 9 * 3 ^ b := by ring
      rw [e2]
      ring
    · rcases hc with rfl | rfl <;> omega
  -- generic assembly given k, a, m with 64^t = 3^a*m+1 and the mod-3 choose fact
  have assemble : ∀ t k a m : ℕ, 2 ≤ a → 64 ^ t = 3 ^ a * m + 1 →
      k % 3 ≠ 0 → ¬ 3 ∣ Nat.choose (2 + 3 ^ a * m) (k - 1) →
      2 < k → k < 2 ^ (6 * t) → Nat.Coprime k (2 ^ (6 * t) + 2) →
      ∃ k' : ℕ, 2 < k' ∧ k' < 2 ^ (6 * t) ∧ Nat.Coprime k' (2 ^ (6 * t) + 2) ∧
        3 ∣ Nat.choose (2 ^ (6 * t) + 2) k' ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k' := by
    intro t k a m ha h64 hk3 hchoose hk2 hklt hcop
    have hpow64 : 64 ^ t = 2 ^ (6 * t) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    have hid : k * Nat.choose (2 ^ (6 * t) + 2) k =
        (2 ^ (6 * t) + 2) * Nat.choose (2 + 3 ^ a * m) (k - 1) := by
      have h := Nat.choose_mul (n := 2 ^ (6 * t) + 2) (k := k) (s := 1) (by omega)
      have e : 2 ^ (6 * t) + 2 - 1 = 2 + 3 ^ a * m := by
        have h64' : 2 ^ (6 * t) = 3 ^ a * m + 1 := by rw [← hpow64, h64]
        omega
      rw [e] at h
      simpa [Nat.choose_one_right, mul_comm] using h
    refine ⟨k, hk2, hklt, hcop, ?_, ?_⟩
    · have h3a : 3 ∣ 3 ^ a * m := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) m
      have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by
        have h64' : 2 ^ (6 * t) = 3 ^ a * m + 1 := by rw [← hpow64, h64]
        omega
      have h3prod : 3 ∣ k * Nat.choose (2 ^ (6 * t) + 2) k := by
        rw [hid]
        exact dvd_mul_of_dvd_left h3n _
      have hp3 : Nat.Prime 3 := by norm_num
      rcases (hp3.dvd_mul.mp h3prod) with h | h
      · exact absurd h (by omega)
      · exact h
    · obtain ⟨c, hc⟩ : ∃ c, 3 ^ a * m = 9 * c := by
        have h9 : 9 ∣ 3 ^ a * m := by
          apply dvd_mul_of_dvd_left
          have e : (9 : ℕ) = 3 ^ 2 := by norm_num
          rw [e]
          exact pow_dvd_pow 3 ha
        obtain ⟨c, hc⟩ := h9
        exact ⟨c, hc⟩
      have h9n : ¬ 9 ∣ 2 ^ (6 * t) + 2 := by
        have h64' : 2 ^ (6 * t) = 3 ^ a * m + 1 := by rw [← hpow64, h64]
        omega
      obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (6 * t) + 2 = 3 * n' := ⟨3 * c + 1, by
        have h64' : 2 ^ (6 * t) = 3 ^ a * m + 1 := by rw [← hpow64, h64]
        omega⟩
      have h3n' : ¬ 3 ∣ n' := by
        intro h
        apply h9n
        obtain ⟨x, hx⟩ := h
        exact ⟨x, by omega⟩
      rintro ⟨w, hw⟩
      have heq : 3 * (k * w) = n' * Nat.choose (2 + 3 ^ a * m) (k - 1) := by
        have h1 : k * (9 * w) = (3 * n') * Nat.choose (2 + 3 ^ a * m) (k - 1) := by
          rw [← hw, ← hn']
          exact hid
        have h2 : 3 * (3 * (k * w)) = 3 * (n' * Nat.choose (2 + 3 ^ a * m) (k - 1)) := by
          linear_combination h1
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h2
      have h3prod : 3 ∣ n' * Nat.choose (2 + 3 ^ a * m) (k - 1) := ⟨k * w, heq.symm⟩
      have hp3 : Nat.Prime 3 := by norm_num
      rcases (hp3.dvd_mul.mp h3prod) with h | h
      · exact h3n' h
      · exact hchoose h
  intro t a ht ha hband hcase
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hpowpos : 0 < 3 ^ (b + 2) := by positivity
  rcases hcase with ⟨hmod, hcop⟩ | ⟨hmod, hcop⟩
  · -- k = 3^(b+2) + 2, digit = 1
    have hmod' : t % (3 * 3 ^ b) = 3 ^ b := by
      have e1 : b + 2 - 1 = b + 1 := by omega
      have e2 : b + 2 - 2 = b := by omega
      rw [e1, e2] at hmod
      have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
      rw [e3] at hmod
      exact hmod
    obtain ⟨m, hm, hm3⟩ := hdigit b 1 (t / (3 * 3 ^ b)) t (Or.inl rfl) (by
      calc t = (3 * 3 ^ b) * (t / (3 * 3 ^ b)) + 3 ^ b := by
            have hdm := Nat.div_add_mod t (3 * 3 ^ b)
            rw [hmod'] at hdm
            exact hdm.symm
        _ = 3 ^ b * (3 * (t / (3 * 3 ^ b)) + 1) := by ring)
    have hchoose : ¬ 3 ∣ Nat.choose (2 + 3 ^ (b + 2) * m) (3 ^ (b + 2) + 2 - 1) := by
      have h := hA (b + 2) m (by omega)
      have e : 3 ^ (b + 2) + 2 - 1 = 3 ^ (b + 2) + 1 := by omega
      rw [e]
      have h2 : Nat.choose (2 + 3 ^ (b + 2) * m) (3 ^ (b + 2) + 1) % 3 = 2 := by
        rw [h]; omega
      omega
    have hk3 : (3 ^ (b + 2) + 2) % 3 ≠ 0 := by
      have hd : 3 ∣ 3 ^ (b + 2) := dvd_pow_self 3 (by omega)
      omega
    exact assemble t (3 ^ (b + 2) + 2) (b + 2) m (by omega) hm hk3 hchoose
      (by omega) (by omega) hcop
  · -- k = 2 * 3^(b+2) + 1, digit = 2
    have hmod' : t % (3 * 3 ^ b) = 2 * 3 ^ b := by
      have e1 : b + 2 - 1 = b + 1 := by omega
      have e2 : b + 2 - 2 = b := by omega
      rw [e1, e2] at hmod
      have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
      rw [e3] at hmod
      exact hmod
    obtain ⟨m, hm, hm3⟩ := hdigit b 2 (t / (3 * 3 ^ b)) t (Or.inr rfl) (by
      calc t = (3 * 3 ^ b) * (t / (3 * 3 ^ b)) + 2 * 3 ^ b := by
            have hdm := Nat.div_add_mod t (3 * 3 ^ b)
            rw [hmod'] at hdm
            exact hdm.symm
        _ = 3 ^ b * (3 * (t / (3 * 3 ^ b)) + 2) := by ring)
    have hchoose : ¬ 3 ∣ Nat.choose (2 + 3 ^ (b + 2) * m) (2 * 3 ^ (b + 2) + 1 - 1) := by
      have h := hB (b + 2) m (by omega) hm3
      have e : 2 * 3 ^ (b + 2) + 1 - 1 = 2 * 3 ^ (b + 2) := by omega
      rw [e]
      omega
    have hk3 : (2 * 3 ^ (b + 2) + 1) % 3 ≠ 0 := by
      have hd : 3 ∣ 2 * 3 ^ (b + 2) := by
        apply dvd_mul_of_dvd_right
        exact dvd_pow_self 3 (by omega)
      omega
    exact assemble t (2 * 3 ^ (b + 2) + 1) (b + 2) m (by omega) hm hk3 hchoose
      (by omega) hband hcop
