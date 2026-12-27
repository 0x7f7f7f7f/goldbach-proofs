import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumPrimeFactorQuotientSumMod : (∀ n : ℕ, 2 ≤ n → Squarefree n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ n / p - 1) → n ∣ (∑ p ∈ n.primeFactors, n / p) - 1) := by
  intro n hn hsq hcond
  have hn0 : n ≠ 0 := by omega
  have hprime_dvd : ∀ q ∈ n.primeFactors,
      q ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    intro q hq
    obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
    have hsplit : (∑ p ∈ n.primeFactors, n / p) =
        n / q + ∑ p ∈ n.primeFactors.erase q, n / p :=
      (Finset.add_sum_erase _ _ hq).symm
    have hrest : q ∣ ∑ p ∈ n.primeFactors.erase q, n / p := by
      apply Finset.dvd_sum
      intro p hp
      rw [Finset.mem_erase] at hp
      obtain ⟨hpq, hpmem⟩ := hp
      obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpmem
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes hpprime hqprime).mpr hpq
      have hpq_dvd : p * q ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
      obtain ⟨k, hk⟩ := hpq_dvd
      have hdiv : n / p = q * k := by
        rw [hk, mul_assoc]
        exact Nat.mul_div_cancel_left _ hpprime.pos
      rw [hdiv]
      exact dvd_mul_right q k
    have hqterm : q ∣ n / q - 1 := hcond q hqprime hqdvd
    have hpos : 1 ≤ n / q :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos
    have heq : (∑ p ∈ n.primeFactors, n / p) - 1 =
        (n / q - 1) + ∑ p ∈ n.primeFactors.erase q, n / p := by
      rw [hsplit]
      omega
    rw [heq]
    exact dvd_add hqterm hrest
  have hprod : ∏ p ∈ n.primeFactors, p ∣
      (∑ p ∈ n.primeFactors, n / p) - 1 :=
    Finset.prod_primes_dvd _
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hprime_dvd
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod
