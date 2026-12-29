import Mathlib

theorem Conjectures.Goldbach.AlgfGringQuadraticIdealNonvanishingConjectureVerbena : (∀ (a b : ℕ), (b - a = 126 ∧ 105 * a - 83 * b = 687404 ∧ b % 289 = 57 ∧ Nat.Prime a ∧ Nat.Prime b ∧ a ^ 2 = a * a ∧ (42 * a + 35 * b) % 173 = 15) → (b % 289 = 57 ∧ (42 * a + 35 * b) % 173 = 15 ∧ 105 * a - 83 * b = 687404) ∧ (Nat.Prime a ∧ a ^ 2 = a * a ∧ b - a = 126 ∧ Nat.Prime b)) := by
  intro a b h
  exact ⟨⟨h.2.2.1, h.2.2.2.2.2.2, h.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.1, h.2.2.2.2.1⟩⟩
