import Mathlib

theorem Conjectures.Goldbach.AgocQuatOneSevenPosOrthantUniformConjectureCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 152 → a + b + c = 912 → a % 38 = 0 → c % 76 = 0 → 210 < a → c < 410 → a < b ∧ b < c ∧ Even b ∧ c - a = 152 ∧ a + b + c = 912 ∧ a % 38 = 0 ∧ c % 76 = 0 ∧ 210 < a ∧ c < 410) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
