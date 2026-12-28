import Mathlib

theorem Conjectures.Goldbach.Gn39HeadShuntingCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → b - a = 33 → c - b = 33 → d - c = 33 → a + b + c + d = 726 → Even a → d % 21 = 0 → a < b ∧ b < c ∧ c < d ∧ b - a = 33 ∧ c - b = 33 ∧ d - c = 33 ∧ a + b + c + d = 726 ∧ Even a ∧ d % 21 = 0) := by
  exact fun _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
