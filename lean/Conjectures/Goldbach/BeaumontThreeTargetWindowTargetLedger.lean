import Mathlib

theorem Conjectures.Goldbach.BeaumontThreeTargetWindowTargetLedger : (∀ (a b : ℕ), ((6 * a + b) % 47 = 8 ∧ Nat.Prime b ∧ a > 15912 ∧ 7 * a - 2 * b = 79813 ∧ Nat.Prime a ∧ a % 61 = 19 ∧ b - a = 96) → (b - a = 96 ∧ a > 15912 ∧ Nat.Prime a) ∧ (a % 61 = 19 ∧ Nat.Prime b ∧ (6 * a + b) % 47 = 8 ∧ 7 * a - 2 * b = 79813)) := by
  intro a b h
  exact ⟨⟨h.2.2.2.2.2.2, h.2.2.1, h.2.2.2.2.1⟩, ⟨h.2.2.2.2.2.1, h.2.1, h.1, h.2.2.2.1⟩⟩
