import Mathlib

theorem Conjectures.Goldbach.FocusThreeBandGapFactors : (by
  classical
  exact ∀ n x : ℕ,
    let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3 * x ∧ 3 * x < 2 * n ∧ 1 < n - x ∧ n < (n - x).minFac ^ 5
    let hit (n i x : ℕ) := ∃ r ∈ (n - x).primeFactors, r ^ 2 ≤ n ∧
      (if r ^ 4 ≤ n then 0 else if r ^ 3 ≤ n then 1 else 2 : ℕ) = i
    let B (n i : ℕ) := (C n).filter (hit n i)
    x ∈ (B n 0 ∩ B n 2) \ B n 1 → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧
      r ∣ n - x ∧ s ∣ n - x ∧ r * s ∣ n - x ∧ n < r ^ 5 ∧ r ^ 4 ≤ n ∧
      n < s ^ 3 ∧ s ^ 2 ≤ n ∧
      ∀ t ∈ (n - x).primeFactors, t ^ 2 ≤ n → t ^ 4 ≤ n ∨ n < t ^ 3) := by
  intro n x C hit B hx
  obtain ⟨hx02, hx1⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hx0, hx2⟩ := Finset.mem_inter.mp hx02
  obtain ⟨hxC, h0⟩ := Finset.mem_filter.mp hx0
  obtain ⟨-, h2⟩ := Finset.mem_filter.mp hx2
  obtain ⟨hxrange, hxprime, h3x, hx23, hgt1, hmin⟩ := Finset.mem_filter.mp hxC
  have hxn : x < n := Finset.mem_range.mp hxrange
  obtain ⟨r, hr_mem, hr2, hrband⟩ := h0
  obtain ⟨s, hs_mem, hs2, hsband⟩ := h2
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hs_prime : s.Prime := Nat.prime_of_mem_primeFactors hs_mem
  have hr_dvd : r ∣ n - x := Nat.dvd_of_mem_primeFactors hr_mem
  have hs_dvd : s ∣ n - x := Nat.dvd_of_mem_primeFactors hs_mem
  have hr4 : r ^ 4 ≤ n := by
    by_contra h
    split_ifs at hrband <;> omega
  have hs3 : n < s ^ 3 := by
    by_contra h
    split_ifs at hsband <;> omega
  have hrs : r ≠ s := by
    intro h
    subst h
    have h34 : r ^ 3 < r ^ 4 := Nat.pow_lt_pow_right hr_prime.one_lt (by norm_num)
    omega
  have hmin_le : (n - x).minFac ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd
  have hr5 : n < r ^ 5 := lt_of_lt_of_le hmin (Nat.pow_le_pow_left hmin_le 5)
  have hrs_dvd : r * s ∣ n - x :=
    ((Nat.coprime_primes hr_prime hs_prime).mpr hrs).mul_dvd_of_dvd_of_dvd hr_dvd hs_dvd
  refine ⟨r, s, hr_prime, hs_prime, hrs, hr_dvd, hs_dvd, hrs_dvd, hr5, hr4, hs3, hs2, ?_⟩
  intro t ht ht2
  by_cases h4 : t ^ 4 ≤ n
  · exact Or.inl h4
  · refine Or.inr ?_
    by_contra h3
    have ht3 : t ^ 3 ≤ n := Nat.le_of_not_lt h3
    apply hx1
    refine Finset.mem_filter.mpr ⟨?_, t, ht, ht2, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxn, hxprime, h3x, hx23, hgt1, hmin⟩
    · simp [h4, ht3]
