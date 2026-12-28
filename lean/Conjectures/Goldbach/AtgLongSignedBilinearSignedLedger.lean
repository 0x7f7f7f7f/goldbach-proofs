import Mathlib

theorem Conjectures.Goldbach.AtgLongSignedBilinearSignedLedger : (∀ (k m : ℕ), m < 15614 → m - k = 90 → Nat.Prime k → k % 47 = 35 → Nat.Prime m → (5 * k + 3 * m) % 37 = 2 → k + 5 * m = 93156 → (Nat.Prime k ∧ k + 5 * m = 93156 ∧ m < 15614) ∧ (Nat.Prime m ∧ k % 47 = 35 ∧ m - k = 90 ∧ (5 * k + 3 * m) % 37 = 2)) := by
  intro k m h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h3, h7, h1⟩, ⟨h5, h4, h2, h6⟩⟩
