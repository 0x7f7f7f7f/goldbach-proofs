import Mathlib

theorem Conjectures.Goldbach.BalancedChenResidueFive : (by
  classical
  exact ∀ n p q : ℕ, 25 ≤ n → n % 6 = 4 → Nat.Prime p → Nat.Prime q →
    p + q = n → (p + 2).primeFactorsList.length ≤ 2 →
    (q + 2).primeFactorsList.length ≤ 2 →
    (p - q) ^ 2 ≤ n → (q - p) ^ 2 ≤ n →
    (5 ≤ p ∧ 5 ≤ q ∧ Odd p ∧ Odd q ∧ p % 6 = 5 ∧ q % 6 = 5 ∧
      (p + 2) % 6 = 1 ∧ (q + 2) % 6 = 1)) := by
  intro n p q hn hnmod hp hq hsum _hchenp _hchenq hbalp hbalq
  have hp5 : 5 ≤ p := by
    by_contra h
    push_neg at h
    have hd : (q - p) + 2 * p = n := by omega
    nlinarith [hbalq, hd, hn, h]
  have hq5 : 5 ≤ q := by
    by_contra h
    push_neg at h
    have hd : (p - q) + 2 * q = n := by omega
    nlinarith [hbalp, hd, hn, h]
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq : p = 3 := (hp.dvd_iff_eq (by norm_num)).mp hdvd
    omega
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have heq : q = 3 := (hq.dvd_iff_eq (by norm_num)).mp hdvd
    omega
  have hpmod2 : p % 2 = 1 := by
    obtain ⟨a, ha⟩ := hpodd
    omega
  have hqmod2 : q % 2 = 1 := by
    obtain ⟨b, hb⟩ := hqodd
    omega
  have hpmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hqmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hp6 : p % 6 = 5 := by omega
  have hq6 : q % 6 = 5 := by omega
  exact ⟨hp5, hq5, hpodd, hqodd, hp6, hq6, by omega, by omega⟩
