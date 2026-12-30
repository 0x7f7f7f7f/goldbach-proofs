import Mathlib

theorem Conjectures.Goldbach.WindowSharedOffsetResidue : (by
  classical
  exact ∀ n p q : ℕ, Even n → Nat.Prime p → Nat.Prime q →
    Nat.Prime (q + 6) → p + q = n →
    (Odd p ∧ Odd q ∧ 3 ≤ p ∧ 5 ≤ q ∧
      (q % 6 = 1 ∨ q % 6 = 5) ∧ (q + 6) % 6 = q % 6 ∧
      (p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5) ∧
      (p + q) % 6 = n % 6)) := by
  intro n p q hn hp hq hq6 hsum
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hq6
  have hq3 : q ≠ 3 := by
    rintro rfl
    norm_num at hq6
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨r, hr⟩ := hn
  have hpodd : Odd p := by
    obtain ⟨a, ha⟩ := hqodd
    use r - a - 1
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hq2le : 2 ≤ q := hq.two_le
  have hqmod3 : q % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have heq : q = 3 := (hq.dvd_iff_eq (by norm_num)).mp hdvd
    exact hq3 heq
  obtain ⟨a, ha⟩ := hpodd
  obtain ⟨b, hb⟩ := hqodd
  have hpodd : Odd p := ⟨a, ha⟩
  have hqodd : Odd q := ⟨b, hb⟩
  refine ⟨hpodd, hqodd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
