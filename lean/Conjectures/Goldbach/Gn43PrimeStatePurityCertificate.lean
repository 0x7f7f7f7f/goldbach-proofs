import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Gn43PrimeStatePurityCertificate : (∀ (u v w : ℕ), u < v → v < w → v = 2 * u → w = 3 * u → u % 7 = 0 → w - u = 154 → u + v + w = 462 → Odd u → v % 14 = 0 → u < v ∧ v < w ∧ v = 2 * u ∧ w = 3 * u ∧ u % 7 = 0 ∧ w - u = 154 ∧ u + v + w = 462 ∧ Odd u ∧ v % 14 = 0) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
