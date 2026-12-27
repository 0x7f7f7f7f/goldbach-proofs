import Mathlib

theorem Conjectures.ArxivProblems.EvenBandThreeAdicDigitMatching : (∀ t b : ℕ, 0 < t → 2 ≤ b → 2 * 3 ^ b + 1 < 2 ^ (6 * t) → (((((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 1 ∨ ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2) ∧ Nat.Coprime (3 ^ b + 2) (2 ^ (6 * t) + 2)) ∨ (((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 2 ∧ Nat.Coprime (2 * 3 ^ b + 1) (2 ^ (6 * t) + 2))) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
  haveI hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  -- Lucas: C(3^b * m + s, 3^b) ≡ m (mod 3) for s < 3^b
  have hL1 : ∀ b m s : ℕ, s < 3 ^ b →
      Nat.choose (3 ^ b * m + s) (3 ^ b) % 3 = m % 3 := by
    intro b
    induction b with
    | zero =>
      intro m s hs
      have hs0 : s = 0 := by simpa using hs
      simp [hs0]
    | succ b ih =>
      intro m s hs
      have hp : 0 < 3 ^ b := by positivity
      have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
      have hdm := Nat.div_add_mod s 3
      have hs3 : s / 3 < 3 ^ b := by
        rw [e3] at hs
        omega
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 ^ (b + 1) * m + s) (k := 3 ^ (b + 1))
      unfold Nat.ModEq at h
      have hnmod : (3 ^ (b + 1) * m + s) % 3 = s % 3 := by
        have hd : 3 ∣ 3 ^ (b + 1) * m := by
          apply dvd_mul_of_dvd_left
          exact dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      have hndiv : (3 ^ (b + 1) * m + s) / 3 = 3 ^ b * m + s / 3 := by
        have e : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by ring
        omega
      have hkmod : (3 ^ (b + 1)) % 3 = 0 := by
        have hd : 3 ∣ 3 ^ (b + 1) := dvd_pow_self 3 (by omega)
        omega
      have hkdiv : (3 ^ (b + 1)) / 3 = 3 ^ b := by omega
      rw [hnmod, hndiv, hkmod, hkdiv] at h
      simp only [Nat.choose_zero_right, one_mul] at h
      rw [h, ih m (s / 3) hs3]
  -- Lucas: C(3^b * m + s, 2 * 3^b) ≡ C(m, 2) (mod 3) for s < 3^b
  have hL2 : ∀ b m s : ℕ, s < 3 ^ b →
      Nat.choose (3 ^ b * m + s) (2 * 3 ^ b) % 3 = Nat.choose m 2 % 3 := by
    intro b
    induction b with
    | zero =>
      intro m s hs
      have hs0 : s = 0 := by simpa using hs
      simp [hs0]
    | succ b ih =>
      intro m s hs
      have hp : 0 < 3 ^ b := by positivity
      have e3 : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by ring
      have hdm := Nat.div_add_mod s 3
      have hs3 : s / 3 < 3 ^ b := by
        rw [e3] at hs
        omega
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := 3 ^ (b + 1) * m + s) (k := 2 * 3 ^ (b + 1))
      unfold Nat.ModEq at h
      have hnmod : (3 ^ (b + 1) * m + s) % 3 = s % 3 := by
        have hd : 3 ∣ 3 ^ (b + 1) * m := by
          apply dvd_mul_of_dvd_left
          exact dvd_pow_self 3 (by omega)
        obtain ⟨u, hu⟩ := hd
        omega
      have hndiv : (3 ^ (b + 1) * m + s) / 3 = 3 ^ b * m + s / 3 := by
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
      rw [h, ih m (s / 3) hs3]
  -- Lucas: C(3^b * m + s, 3^b + 1) ≡ (s % 3) * (m % 3) (mod 3) for 1 ≤ b, s < 3^b
  have hLA : ∀ b m s : ℕ, 1 ≤ b → s < 3 ^ b →
      Nat.choose (3 ^ b * m + s) (3 ^ b + 1) % 3 = ((s % 3) * (m % 3)) % 3 := by
    intro b m s hb hs
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hp : 0 < 3 ^ c := by positivity
    have e3 : (3 : ℕ) ^ (c + 1) = 3 * 3 ^ c := by ring
    have hdm := Nat.div_add_mod s 3
    have hs3 : s / 3 < 3 ^ c := by
      rw [e3] at hs
      omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
      (n := 3 ^ (c + 1) * m + s) (k := 3 ^ (c + 1) + 1)
    unfold Nat.ModEq at h
    have hnmod : (3 ^ (c + 1) * m + s) % 3 = s % 3 := by
      have hd : 3 ∣ 3 ^ (c + 1) * m := by
        apply dvd_mul_of_dvd_left
        exact dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd
      omega
    have hndiv : (3 ^ (c + 1) * m + s) / 3 = 3 ^ c * m + s / 3 := by
      have e : 3 ^ (c + 1) * m = 3 * (3 ^ c * m) := by ring
      omega
    have hkmod : (3 ^ (c + 1) + 1) % 3 = 1 := by
      have hd : 3 ∣ 3 ^ (c + 1) := dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd
      omega
    have hkdiv : (3 ^ (c + 1) + 1) / 3 = 3 ^ c := by omega
    rw [hnmod, hndiv, hkmod, hkdiv, Nat.choose_one_right, Nat.mul_mod,
      hL1 c m (s / 3) hs3, Nat.mod_mod] at h
    exact h
  -- v3 of N = 2^(6t) + 2 is exactly 1
  have hN9 : ∀ t : ℕ, (2 ^ (6 * t) + 2) % 9 = 3 := by
    intro t
    have h64 : 2 ^ (6 * t) = 64 ^ t := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, mul_comm]
    have hmod : (64 : ℕ) ^ t % 9 = 1 := by
      have h : (64 : ℕ) ≡ 1 [MOD 9] := by decide
      have h2 := h.pow t
      unfold Nat.ModEq at h2
      simpa using h2
    omega
  -- generic assembly: any k not divisible by 3 with 3 ∤ C(N-1, k-1) is a witness
  have assemble : ∀ t k : ℕ, k % 3 ≠ 0 →
      ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (k - 1) →
      2 < k → k < 2 ^ (6 * t) → Nat.Coprime k (2 ^ (6 * t) + 2) →
      ∃ k' : ℕ, 2 < k' ∧ k' < 2 ^ (6 * t) ∧ Nat.Coprime k' (2 ^ (6 * t) + 2) ∧
        3 ∣ Nat.choose (2 ^ (6 * t) + 2) k' ∧
        ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k' := by
    intro t k hk3 hchoose hk2 hklt hcop
    have h9 := hN9 t
    have hid : k * Nat.choose (2 ^ (6 * t) + 2) k =
        (2 ^ (6 * t) + 2) * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
      have h := Nat.choose_mul (n := 2 ^ (6 * t) + 2) (k := k) (s := 1) (by omega)
      have e : 2 ^ (6 * t) + 2 - 1 = 2 ^ (6 * t) + 1 := by omega
      rw [e] at h
      simpa [Nat.choose_one_right, mul_comm] using h
    refine ⟨k, hk2, hklt, hcop, ?_, ?_⟩
    · have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
      have h3prod : 3 ∣ k * Nat.choose (2 ^ (6 * t) + 2) k := by
        rw [hid]
        exact dvd_mul_of_dvd_left h3n _
      have hp3 : Nat.Prime 3 := by norm_num
      rcases (hp3.dvd_mul.mp h3prod) with h | h
      · exact absurd h (by omega)
      · exact h
    · obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (6 * t) + 2 = 3 * n' := by
        have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
        obtain ⟨n', hn'⟩ := h3n
        exact ⟨n', hn'⟩
      have h3n' : ¬ 3 ∣ n' := by
        rintro ⟨x, hx⟩
        omega
      rintro ⟨w, hw⟩
      have heq : 3 * (k * w) = n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
        have h1 : k * (9 * w) = (3 * n') * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
          rw [← hw, ← hn']
          exact hid
        have h2 : 3 * (3 * (k * w)) = 3 * (n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1)) := by
          linear_combination h1
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h2
      have h3prod : 3 ∣ n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := ⟨k * w, heq.symm⟩
      have hp3 : Nat.Prime 3 := by norm_num
      rcases (hp3.dvd_mul.mp h3prod) with h | h
      · exact h3n' h
      · exact hchoose h
  intro t b ht hb hband hcase
  set m := (2 ^ (6 * t) + 1) / 3 ^ b with hm
  set s := (2 ^ (6 * t) + 1) % 3 ^ b with hs
  have hp : 0 < 3 ^ b := by positivity
  have hdecomp : 2 ^ (6 * t) + 1 = 3 ^ b * m + s := by
    rw [hm, hs]
    exact (Nat.div_add_mod (2 ^ (6 * t) + 1) (3 ^ b)).symm
  have hslt : s < 3 ^ b := Nat.mod_lt _ hp
  have hs3 : s % 3 = 2 := by
    have h9 := hN9 t
    have hd : 3 ∣ 3 ^ b * m := by
      apply dvd_mul_of_dvd_left
      exact dvd_pow_self 3 (by omega)
    obtain ⟨u, hu⟩ := hd
    omega
  rcases hcase with ⟨hdig, hcop⟩ | ⟨hdig, hcop⟩
  · -- k = 3^b + 2, digit_b ≥ 1
    have hchoose : ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (3 ^ b + 2 - 1) := by
      have e : 3 ^ b + 2 - 1 = 3 ^ b + 1 := by omega
      have hmod : Nat.choose (2 ^ (6 * t) + 1) (3 ^ b + 2 - 1) % 3 =
          ((s % 3) * (m % 3)) % 3 := by
        rw [e, hdecomp]
        exact hLA b m s (by omega) hslt
      rw [hs3] at hmod
      rcases hdig with h1 | h1 <;> rw [h1] at hmod <;> omega
    have hk3 : (3 ^ b + 2) % 3 ≠ 0 := by
      have hd : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd
      omega
    exact assemble t (3 ^ b + 2) hk3 hchoose (by omega) (by omega) hcop
  · -- k = 2 * 3^b + 1, digit_b = 2
    have hchoose : ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (2 * 3 ^ b + 1 - 1) := by
      have e : 2 * 3 ^ b + 1 - 1 = 2 * 3 ^ b := by omega
      have hmod : Nat.choose (2 ^ (6 * t) + 1) (2 * 3 ^ b + 1 - 1) % 3 =
          Nat.choose m 2 % 3 := by
        rw [e, hdecomp]
        exact hL2 b m s hslt
      have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
        (n := m) (k := 2)
      unfold Nat.ModEq at h2
      rw [hdig] at h2
      norm_num at h2
      omega
    have hk3 : (2 * 3 ^ b + 1) % 3 ≠ 0 := by
      have hd : 3 ∣ 2 * 3 ^ b := by
        apply dvd_mul_of_dvd_right
        exact dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd
      omega
    exact assemble t (2 * 3 ^ b + 1) hk3 hchoose (by omega) hband hcop
