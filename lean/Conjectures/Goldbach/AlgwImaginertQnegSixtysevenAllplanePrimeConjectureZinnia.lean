import Mathlib

theorem Conjectures.Goldbach.AlgwImaginertQnegSixtysevenAllplanePrimeConjectureZinnia : (∀ (k m : ℕ), (109 * k - 87 * m = 698360 ∧ Nat.Prime k ∧ 0 < 2 ^ k ∧ Nat.Prime m ∧ k % 313 = 82 ∧ (44 * k + 37 * m) % 181 = 170 ∧ m - k = 146) → (Nat.Prime m ∧ m - k = 146 ∧ (44 * k + 37 * m) % 181 = 170) ∧ (k % 313 = 82 ∧ 0 < 2 ^ k ∧ Nat.Prime k ∧ 109 * k - 87 * m = 698360)) := by
  intro k m h
  exact ⟨⟨h.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.1, h.2.1, h.1⟩⟩
