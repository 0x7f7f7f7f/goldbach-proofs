import Mathlib

theorem Conjectures.Goldbach.Gn57PrimitiveLatticeWatchtowersCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 72 → c - b = 72 → a + b + c = 864 → a % 36 = 0 → c % 60 = 0 → 180 < a → c < 400 → a < b ∧ b < c ∧ b - a = 72 ∧ c - b = 72 ∧ a + b + c = 864 ∧ a % 36 = 0 ∧ c % 60 = 0 ∧ 180 < a ∧ c < 400) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
