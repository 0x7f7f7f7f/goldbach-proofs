import Mathlib

theorem Conjectures.ArxivProblems.EvenBandTwoAdicChooseValuation : (∀ r j v u : ℕ, 0 < j → j < 2 ^ r → Odd u → j = 2 ^ v * u → 2 ^ (r - v) ∣ Nat.choose (2 ^ r) j ∧ ¬ 2 ^ (r - v + 1) ∣ Nat.choose (2 ^ r) j) := by
  intro r j v u hj hlt hu he
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have h2 : ¬ 2 ∣ u := by obtain ⟨k,hk⟩ := hu; omega
  have hjv : j.factorization 2 = v := by
    rw [he, Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2, Nat.add_zero]
  have h := Nat.factorization_choose_prime_pow Nat.prime_two hlt.le hj.ne'
  rw [hjv] at h
  have hp := Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hlt.le).ne' (k := r - v)
  rw [hp, Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hlt.le).ne', h]
  omega
