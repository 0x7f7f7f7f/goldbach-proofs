import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffDiagonalQuarantineCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 84 → a + b + c = 807 → b % 19 = 3 → c % 29 = 21 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 84 ∧ a + b + c = 807 ∧ b % 19 = 3 ∧ c % 29 = 21) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
