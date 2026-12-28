import Mathlib

theorem Conjectures.Goldbach.Gs01BlockInterlacingIntervalBundle : (∀ (x z : ℕ), x + z > 28051 → x % 37 = 25 → Nat.Prime x → z < 14166 → z - x = 96 → (x + 2 * z) % 31 = 3 → Nat.Prime z → (Nat.Prime z ∧ (x + 2 * z) % 31 = 3 ∧ x + z > 28051 ∧ Nat.Prime x) ∧ (x % 37 = 25 ∧ z < 14166 ∧ z - x = 96)) := by
  intro x z h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h7, h6, h1, h3⟩, ⟨h2, h4, h5⟩⟩
