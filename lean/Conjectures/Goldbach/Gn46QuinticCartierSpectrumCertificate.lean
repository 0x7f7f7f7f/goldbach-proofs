import Mathlib

theorem Conjectures.Goldbach.Gn46QuinticCartierSpectrumCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → a + d = 355 → a + c = 330 → d - a = 75 → Even a → Odd b → d % 5 = 0 → a < b ∧ b < c ∧ c < d ∧ a + d = 355 ∧ a + c = 330 ∧ d - a = 75 ∧ Even a ∧ Odd b ∧ d % 5 = 0) := by
  exact fun _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
