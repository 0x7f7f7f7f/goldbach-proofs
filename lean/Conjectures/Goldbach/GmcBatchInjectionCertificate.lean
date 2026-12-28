import Mathlib

theorem Conjectures.Goldbach.GmcBatchInjectionCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 192 → a + b + c = 1080 → a % 44 = 0 → c % 76 = 0 → 240 < a → c < 480 → a < b ∧ b < c ∧ Even b ∧ c - a = 192 ∧ a + b + c = 1080 ∧ a % 44 = 0 ∧ c % 76 = 0 ∧ 240 < a ∧ c < 480) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
