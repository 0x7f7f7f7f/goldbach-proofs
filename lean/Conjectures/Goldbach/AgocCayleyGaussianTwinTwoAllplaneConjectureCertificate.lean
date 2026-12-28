import Mathlib

theorem Conjectures.Goldbach.AgocCayleyGaussianTwinTwoAllplaneConjectureCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 144 → a + b + c = 864 → a % 36 = 0 → c % 60 = 0 → 200 < a → c < 400 → a < b ∧ b < c ∧ Even b ∧ c - a = 144 ∧ a + b + c = 864 ∧ a % 36 = 0 ∧ c % 60 = 0 ∧ 200 < a ∧ c < 400) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
