import Mathlib

theorem Conjectures.Goldbach.Gn57FordFanAngularBinsCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 56 → c - b = 56 → a + b + c = 693 → a % 25 = 0 → c % 41 = 0 → 170 < a → c < 300 → a < b ∧ b < c ∧ b - a = 56 ∧ c - b = 56 ∧ a + b + c = 693 ∧ a % 25 = 0 ∧ c % 41 = 0 ∧ 170 < a ∧ c < 300) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
