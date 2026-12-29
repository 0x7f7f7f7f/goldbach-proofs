import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgwRealinertQrealNinetythreeAllplanePrimeConjectureYonder : (∀ (k m : ℕ), (id k = k ∧ m - k = 110 ∧ k % 173 = 78 ∧ Nat.Prime k ∧ (29 * k + 22 * m) % 103 = 75 ∧ 79 * k - 57 * m = 615824 ∧ Nat.Prime m) → (Nat.Prime m ∧ id k = k) ∧ (79 * k - 57 * m = 615824 ∧ (29 * k + 22 * m) % 103 = 75) ∧ (Nat.Prime k ∧ m - k = 110 ∧ k % 173 = 78)) := by
  intro k m h1
  exact ⟨⟨h1.2.2.2.2.2.2, h1.1⟩, ⟨⟨h1.2.2.2.2.2.1, h1.2.2.2.2.1⟩, ⟨h1.2.2.2.1, ⟨h1.2.1, h1.2.2.1⟩⟩⟩⟩
