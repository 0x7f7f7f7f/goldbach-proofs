import Mathlib

theorem Conjectures.Goldbach.C1SmoothParityGapPrimeRecord : (∀ (t u : ℕ), t > 13574 → t + u = 27348 → Nat.Prime t → u - t < 133 → 3 * u - t = 27536 → Nat.Prime u → u % 41 = 27 → u % 41 = 27 ∧ u - t < 133 ∧ Nat.Prime u ∧ Nat.Prime t ∧ t > 13574 ∧ t + u = 27348 ∧ 3 * u - t = 27536) := by
  classical
  intro t u h0 h1 h2 h3 h4 h5 h6
  exact ⟨h6, h3, h5, h2, h0, h1, h4⟩
