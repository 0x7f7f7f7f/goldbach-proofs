import Mathlib

theorem Conjectures.Goldbach.AgfPseriesZnegFiveNonufdUniversalConjectureTopaz : (∀ (a b : ℕ), (b % 151 = 134 ∧ Nat.Prime a ∧ [a].length = 1 ∧ b - a = 94 ∧ (27 * a + 20 * b) % 89 = 85 ∧ Nat.Prime b ∧ 74 * a - 53 * b = 576151) → (b - a = 94 ∧ (27 * a + 20 * b) % 89 = 85 ∧ b % 151 = 134) ∧ (Nat.Prime a ∧ Nat.Prime b ∧ [a].length = 1 ∧ 74 * a - 53 * b = 576151)) := by
  intro a b h
  exact ⟨⟨h.2.2.2.1, h.2.2.2.2.1, h.1⟩, ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2⟩⟩
