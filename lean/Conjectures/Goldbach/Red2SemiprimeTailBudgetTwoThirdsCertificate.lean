import Mathlib

theorem Conjectures.Goldbach.Red2SemiprimeTailBudgetTwoThirdsCertificate : (∀ (u v : ℕ), v % 41 = 17 → Nat.Prime v → v % 13 = 6 → v - u = 102 → 8080 > v → Nat.Prime u → u % 29 = 5 → v > u → u > 7930 → u + v = 16004 → 8080 > v ∧ v > u ∧ u % 29 = 5 ∧ Nat.Prime u ∧ u > 7930 ∧ u + v = 16004 ∧ Nat.Prime v ∧ v % 13 = 6 ∧ v - u = 102 ∧ v % 41 = 17) := by
  intro u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h5, h8, h7, h6, h9, h10, h2, h3, h4, h1⟩
