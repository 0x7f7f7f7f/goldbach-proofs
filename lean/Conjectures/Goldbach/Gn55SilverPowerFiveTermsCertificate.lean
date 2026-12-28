import Mathlib

theorem Conjectures.Goldbach.Gn55SilverPowerFiveTermsCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 63 → c - b = 63 → a + b + c = 756 → a % 27 = 0 → c % 45 = 0 → 180 < a → c < 330 → a < b ∧ b < c ∧ b - a = 63 ∧ c - b = 63 ∧ a + b + c = 756 ∧ a % 27 = 0 ∧ c % 45 = 0 ∧ 180 < a ∧ c < 330) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
