import Mathlib

theorem Conjectures.Goldbach.Gn11RankPanelCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → a + d = 302 → b + c = 290 → d - a = 74 → Even a → Odd c → b % 11 = 5 → a < b ∧ b < c ∧ c < d ∧ a + d = 302 ∧ b + c = 290 ∧ d - a = 74 ∧ Even a ∧ Odd c ∧ b % 11 = 5) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
