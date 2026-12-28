import Mathlib

theorem Conjectures.Goldbach.PowerFourBlockThresholdCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 192 → a + b + c = 1152 → a % 48 = 0 → c % 80 = 0 → 260 < a → c < 510 → a < b ∧ b < c ∧ Even b ∧ c - a = 192 ∧ a + b + c = 1152 ∧ a % 48 = 0 ∧ c % 80 = 0 ∧ 260 < a ∧ c < 510) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
