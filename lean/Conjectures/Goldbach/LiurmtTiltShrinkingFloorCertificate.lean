import Mathlib

theorem Conjectures.Goldbach.LiurmtTiltShrinkingFloorCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 78 → a + b = 836 → a % 17 = 5 → b % 23 = 20 → 350 < a → b < 480 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 78 ∧ a + b = 836 ∧ a % 17 = 5 ∧ b % 23 = 20 ∧ 350 < a ∧ b < 480) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
