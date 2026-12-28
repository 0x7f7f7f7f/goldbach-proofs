import Mathlib

theorem Conjectures.Goldbach.BmorThm19PsiSqrtCertificate : (∀ (a b : ℕ), 7300 < a → a < b → a % 29 = 13 → Nat.Prime a → b < 7440 → b - a = 90 → b % 41 = 31 → Nat.Prime b → a + b = 14732 → a + b = 14732 ∧ b < 7440 ∧ Nat.Prime b ∧ b % 41 = 31 ∧ Nat.Prime a ∧ b - a = 90 ∧ 7300 < a ∧ a < b ∧ a % 29 = 13) := by
  classical
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h8, h4, h7, h6, h3, h5, h0, h1, h2⟩
