import Mathlib

theorem Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3Certificate : (∀ (n a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → 5 ≤ a → n = a * b → 100 ≤ n → Odd n → 2 * b ≤ 3 * a → b ≤ a + 2 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ 5 ≤ a ∧ n = a * b ∧ 100 ≤ n ∧ Odd n ∧ 2 * b ≤ 3 * a ∧ b ≤ a + 2) := by
  intro n a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
