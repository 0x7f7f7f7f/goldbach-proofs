import Mathlib

theorem Conjectures.Goldbach.TmGoldbach16BlankSearchFinsetCard : (∀ (a b : ℕ), (28 * a - 17 * b = 260247 ∧ Nat.Prime a ∧ (13 * a + 11 * b) % 67 = 56 ∧ Nat.Prime b ∧ a % 89 = 38 ∧ b - a = 92) → Nat.Prime b ∧ a % 89 = 38 ∧ ({a} : Finset ℕ).card = 1 ∧ Nat.Prime a ∧ b - a = 92 ∧ (13 * a + 11 * b) % 67 = 56 ∧ 28 * a - 17 * b = 260247) := by
  rintro a b ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h4, h5, Finset.card_singleton a, h2, h6, h3, h1⟩
