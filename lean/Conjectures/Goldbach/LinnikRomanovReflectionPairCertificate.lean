import Mathlib

theorem Conjectures.Goldbach.LinnikRomanovReflectionPairCertificate : ∀ N m p a q b : ℕ, Even N → ¬ 3 ∣ N → 0 < m → m < N → Odd m → 3 ∣ m → Nat.Prime p → m = p + 2 ^ (a + 1) → Nat.Prime q → N - m = q + 2 ^ (b + 1) → Odd (N - m) ∧ (N - m) % 3 = N % 3 ∧ (N % 3 = 1 ∨ N % 3 = 2) ∧ 0 < N - m ∧ N - m < N ∧ N - (N - m) = m ∧ Odd p ∧ ¬ 3 ∣ p ∧ ((Even a ∧ p % 3 = 1) ∨ (Odd a ∧ p % 3 = 2)) ∧ Odd q ∧ ((Even b ∧ q % 3 = (N % 3 + 1) % 3) ∨ (Odd b ∧ q % 3 = (N % 3 + 2) % 3)) := by
  intro N m p a q b hN h3N hm0 hmN hm h3m hp hrep hq hrep2
  obtain ⟨u, hu⟩ := hN
  obtain ⟨v, hv⟩ := hm
  have hpow_a : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have hm3 : m % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3m
  have hNmod : N % 3 = 1 ∨ N % 3 = 2 := by
    have hlt : N % 3 < 3 := Nat.mod_lt N (by norm_num)
    have hne : N % 3 ≠ 0 := by
      intro h0
      exact h3N (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  have hpow_mod : ∀ c : ℕ, (Even c ∧ (2 ^ (c + 1)) % 3 = 2) ∨ (Odd c ∧ (2 ^ (c + 1)) % 3 = 1) := by
    intro c
    rcases Nat.even_or_odd c with he | ho
    · have he' := he
      obtain ⟨k, hk⟩ := he
      refine Or.inl ⟨he', ?_⟩
      have e : 2 ^ (c + 1) = 2 * 4 ^ k := by
        rw [hk, show k + k + 1 = 2 * k + 1 by ring, pow_succ, pow_mul]
        norm_num [mul_comm]
      rw [e, Nat.mul_mod, Nat.pow_mod]
      norm_num
    · have ho' := ho
      obtain ⟨k, hk⟩ := ho
      refine Or.inr ⟨ho', ?_⟩
      have e : 2 ^ (c + 1) = 4 ^ (k + 1) := by
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
        norm_num
      rw [e, Nat.pow_mod]
      norm_num
  have hpodd : Odd p := ⟨v - 2 ^ a, by omega⟩
  have hqodd : Odd q := ⟨u - v - 1 - 2 ^ b, by omega⟩
  have hpcase : (Even a ∧ p % 3 = 1) ∨ (Odd a ∧ p % 3 = 2) := by
    rcases hpow_mod a with ⟨he, h2⟩ | ⟨ho, h1⟩
    · exact Or.inl ⟨he, by omega⟩
    · exact Or.inr ⟨ho, by omega⟩
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    have hp3 : p % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rcases hpcase with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hqcase : (Even b ∧ q % 3 = (N % 3 + 1) % 3) ∨ (Odd b ∧ q % 3 = (N % 3 + 2) % 3) := by
    rcases hpow_mod b with ⟨he, h2⟩ | ⟨ho, h1⟩
    · exact Or.inl ⟨he, by omega⟩
    · exact Or.inr ⟨ho, by omega⟩
  exact ⟨⟨u - v - 1, by omega⟩, by omega, hNmod, by omega, by omega, by omega, hpodd, hnot3, hpcase, hqodd, hqcase⟩
