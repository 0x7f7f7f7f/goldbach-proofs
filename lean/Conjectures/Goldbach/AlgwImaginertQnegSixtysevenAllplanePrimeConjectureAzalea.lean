import Mathlib

theorem Conjectures.Goldbach.AlgwImaginertQnegSixtysevenAllplanePrimeConjectureAzalea : (∀ (m n : ℕ), (Nat.Prime m ∧ 137 * m - 115 * n = 802214 ∧ (58 * m + 51 * n) % 257 = 56 ∧ [m, n].length = 2 ∧ m % 463 = 177 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ ([m, n].length = 2 ∧ 137 * m - 115 * n = 802214 ∧ m % 463 = 177 ∧ (58 * m + 51 * n) % 257 = 56)) := by
  intro m n h0
  rcases h0 with ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, p6⟩⟩⟩⟩⟩⟩
  exact ⟨⟨p0, ⟨p6, p5⟩⟩, ⟨p3, ⟨p1, ⟨p4, p2⟩⟩⟩⟩
