import Mathlib

theorem Conjectures.Goldbach.ChenTwinModSixCertificate : ∀ X n p q : ℕ, X ≤ n → n ≤ 2 * X → n % 6 = 4 → Nat.Prime p → (p + 2).primeFactorsList.length ≤ 2 → Nat.Prime q → (q + 2).primeFactorsList.length ≤ 2 → p + q = n → Nat.Prime (p + 2) → Odd p ∧ Odd q ∧ 3 ≤ p ∧ 5 ≤ q ∧ p < n ∧ q < n ∧ p < 2 * X ∧ q < 2 * X ∧ 10 ≤ n ∧ ((p = 3 ∧ q % 6 = 1 ∧ (p + 2) % 6 = 5 ∧ (q + 2) % 6 = 3 ∧ 3 ∣ q + 2) ∨ (p % 6 = 5 ∧ q % 6 = 5 ∧ (p + 2) % 6 = 1 ∧ (q + 2) % 6 = 1 ∧ ¬ 3 ∣ p ∧ ¬ 3 ∣ q ∧ ¬ 3 ∣ q + 2)) ∧ (p + 2).primeFactorsList.length = 1 ∧ 1 ≤ (q + 2).primeFactorsList.length ∧ (q + 2).primeFactorsList.length ≤ 2 ∧ (p + 2) + (q + 2) = n + 4 ∧ Nat.Coprime p (p + 2) ∧ Nat.Coprime q (q + 2) := by
  intro X n p q hXn hnX hn6 hp hpchen hq hqchen hsum hptwin
  have hpne2 : p ≠ 2 := by
    intro h
    rw [h] at hptwin
    norm_num at hptwin
  have hpodd : Odd p := hp.odd_of_ne_two hpne2
  obtain ⟨a, ha⟩ := hpodd
  have hpodd : Odd p := ⟨a, ha⟩
  have hqodd : Odd q := ⟨n / 2 - a - 1, by omega⟩
  have hqne2 : q ≠ 2 := by
    intro h
    rw [h] at hqodd
    exact Nat.not_odd_iff_even.mpr (by decide) hqodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnot3ptwin : ¬ 3 ∣ p + 2 := by
    intro hd
    have h3le : 3 ≤ p + 2 := by omega
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hptwin).mp hd with h
    omega
  have hqne3 : q ≠ 3 := by
    intro h
    apply hnot3ptwin
    omega
  have hq5 : 5 ≤ q := by
    have h1 := hq.two_le
    rcases hqodd with ⟨b, hb⟩
    omega
  have hcase : (p = 3 ∧ q % 6 = 1 ∧ (p + 2) % 6 = 5 ∧ (q + 2) % 6 = 3 ∧ 3 ∣ q + 2) ∨
      (p % 6 = 5 ∧ q % 6 = 5 ∧ (p + 2) % 6 = 1 ∧ (q + 2) % 6 = 1 ∧
        ¬ 3 ∣ p ∧ ¬ 3 ∣ q ∧ ¬ 3 ∣ q + 2) := by
    by_cases hp3eq : p = 3
    · exact Or.inl ⟨hp3eq, by omega, by omega, by omega, by omega⟩
    · have hnot3p : ¬ 3 ∣ p := by
        intro hd
        rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd with h
        exact hp3eq h.symm
      have hnot3q : ¬ 3 ∣ q := by
        intro hd
        rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd with h
        exact hqne3 h.symm
      have hnot3q2 : ¬ 3 ∣ q + 2 := by omega
      have hp2mod : p % 2 = 1 := by omega
      have hq2mod : q % 2 = 1 := Nat.odd_iff.mp hqodd
      have hp3mod : p % 3 ≠ 0 := fun h => hnot3p (Nat.dvd_iff_mod_eq_zero.mpr h)
      have hq3mod : q % 3 ≠ 0 := fun h => hnot3q (Nat.dvd_iff_mod_eq_zero.mpr h)
      have hp23mod : (p + 2) % 3 ≠ 0 :=
        fun h => hnot3ptwin (Nat.dvd_iff_mod_eq_zero.mpr h)
      have hq23mod : (q + 2) % 3 ≠ 0 :=
        fun h => hnot3q2 (Nat.dvd_iff_mod_eq_zero.mpr h)
      have hp6 : p % 6 = 5 := by
        have hlt : p % 6 < 6 := Nat.mod_lt p (by norm_num)
        have hcases : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨
            p % 6 = 4 ∨ p % 6 = 5 := by omega
        rcases hcases with h | h | h | h | h | h <;> omega
      have hq6 : q % 6 = 5 := by
        have hlt : q % 6 < 6 := Nat.mod_lt q (by norm_num)
        have hcases : q % 6 = 0 ∨ q % 6 = 1 ∨ q % 6 = 2 ∨ q % 6 = 3 ∨
            q % 6 = 4 ∨ q % 6 = 5 := by omega
        rcases hcases with h | h | h | h | h | h <;> omega
      exact Or.inr ⟨hp6, hq6, by omega, by omega, hnot3p, hnot3q, hnot3q2⟩
  have hplen : (p + 2).primeFactorsList.length = 1 := by
    have hperm := Nat.primeFactorsList_unique (n := p + 2) (l := [p + 2]) (by simp)
      (by
        intro r hr
        simp only [List.mem_singleton] at hr
        rw [hr]
        exact hptwin)
    simpa using hperm.length_eq.symm
  have hqlen1 : 1 ≤ (q + 2).primeFactorsList.length := by
    cases h : (q + 2).primeFactorsList with
    | nil =>
      rw [Nat.primeFactorsList_eq_nil] at h
      omega
    | cons x xs =>
      simp
  have hcop_p : Nat.Coprime p (p + 2) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hd2 : p ∣ 2 := by
      have h := Nat.dvd_sub hd (dvd_refl p)
      simpa using h
    have := Nat.le_of_dvd (by norm_num) hd2
    omega
  have hcop_q : Nat.Coprime q (q + 2) := by
    rw [hq.coprime_iff_not_dvd]
    intro hd
    have hd2 : q ∣ 2 := by
      have h := Nat.dvd_sub hd (dvd_refl q)
      simpa using h
    have := Nat.le_of_dvd (by norm_num) hd2
    omega
  exact ⟨hpodd, hqodd, hp3, hq5, by omega, by omega, by omega, by omega, by omega,
    hcase, hplen, hqlen1, hqchen, by omega, hcop_p, hcop_q⟩
