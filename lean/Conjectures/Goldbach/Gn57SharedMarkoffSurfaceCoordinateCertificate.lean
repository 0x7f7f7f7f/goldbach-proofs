import Mathlib

theorem Conjectures.Goldbach.Gn57SharedMarkoffSurfaceCoordinateCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 96 → a + b + c = 775 → b % 17 = 2 → c % 31 = 28 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 96 ∧ a + b + c = 775 ∧ b % 17 = 2 ∧ c % 31 = 28) := by
  classical
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
