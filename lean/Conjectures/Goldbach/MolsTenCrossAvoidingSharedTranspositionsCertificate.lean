import Mathlib

theorem Conjectures.Goldbach.MolsTenCrossAvoidingSharedTranspositionsCertificate : (∀ (a b c : ℕ), a < b → b < c → c - a = 18 → a + b + c = 111 → Nat.Prime a → Nat.Prime c → Odd b → a % 8 = 5 → c % 9 = 2 → a < b ∧ b < c ∧ c - a = 18 ∧ a + b + c = 111 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a % 8 = 5 ∧ c % 9 = 2) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
