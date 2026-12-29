import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgfRealZsqrtSixTpBinaryConjectureWillow : (∀ (m n : ℕ), (53 * m - 31 * n = 571378 ∧ Nat.Prime m ∧ (21 * m + 14 * n) % 71 = 41 ∧ Nat.Prime n ∧ m * 1 = m ∧ n - m = 96 ∧ n % 113 = 100) → (n % 113 = 100 ∧ Nat.Prime n ∧ m * 1 = m) ∧ (Nat.Prime m ∧ 53 * m - 31 * n = 571378 ∧ (21 * m + 14 * n) % 71 = 41 ∧ n - m = 96)) := by
  intro m n h1
  exact ⟨⟨h1.2.2.2.2.2.2, ⟨h1.2.2.2.1, h1.2.2.2.2.1⟩⟩, ⟨h1.2.1, ⟨h1.1, ⟨h1.2.2.1, h1.2.2.2.2.2.1⟩⟩⟩⟩
