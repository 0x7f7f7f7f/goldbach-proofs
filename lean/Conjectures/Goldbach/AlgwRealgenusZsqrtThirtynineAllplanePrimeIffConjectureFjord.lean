import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.AlgwRealgenusZsqrtThirtynineAllplanePrimeIffConjectureFjord : (∀ (k m : ℕ), ((32 * k + 25 * m) % 113 = 20 ∧ Nat.Prime m ∧ k ^ 1 = k ∧ k % 197 = 50 ∧ 85 * k - 63 * m = 630134 ∧ m - k = 128 ∧ Nat.Prime k) → (Nat.Prime m ∧ k % 197 = 50) ∧ (85 * k - 63 * m = 630134 ∧ Nat.Prime k) ∧ (m - k = 128 ∧ k ^ 1 = k ∧ (32 * k + 25 * m) % 113 = 20)) := by
  intro k m h1
  exact ⟨⟨h1.2.1, h1.2.2.2.1⟩, ⟨⟨h1.2.2.2.2.1, h1.2.2.2.2.2.2⟩, ⟨h1.2.2.2.2.2.1, ⟨h1.2.2.1, h1.1⟩⟩⟩⟩
