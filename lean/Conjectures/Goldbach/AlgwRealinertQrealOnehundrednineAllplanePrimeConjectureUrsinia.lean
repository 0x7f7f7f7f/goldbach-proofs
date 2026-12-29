import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgwRealinertQrealOnehundrednineAllplanePrimeConjectureUrsinia : (∀ (m n : ℕ), (Nat.Prime m ∧ 131 * m - 109 * n = 776150 ∧ (55 * m + 48 * n) % 239 = 131 ∧ m ^ 2 = m * m ∧ m % 439 = 434 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (m ^ 2 = m * m ∧ 131 * m - 109 * n = 776150 ∧ m % 439 = 434 ∧ (55 * m + 48 * n) % 239 = 131)) := by
  intro m n h1
  exact ⟨⟨h1.1, ⟨h1.2.2.2.2.2.2, h1.2.2.2.2.2.1⟩⟩, ⟨h1.2.2.2.1, ⟨h1.2.1, ⟨h1.2.2.2.2.1, h1.2.2.1⟩⟩⟩⟩
