import Mathlib

theorem Conjectures.Goldbach.Red2SemiprimeTailBudgetSixTenthsCertificate : (∀ (m a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → 5 ≤ a → m = a * b → 300 ≤ m → Odd m → 10 * a ≤ 6 * b → b < 2 * a → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ 5 ≤ a ∧ m = a * b ∧ 300 ≤ m ∧ Odd m ∧ 10 * a ≤ 6 * b ∧ b < 2 * a) := by
  intro m a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
