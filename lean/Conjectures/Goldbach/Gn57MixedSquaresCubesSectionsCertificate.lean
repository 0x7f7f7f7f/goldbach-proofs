import Mathlib

theorem Conjectures.Goldbach.Gn57MixedSquaresCubesSectionsCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 90 → a + b + c = 549 → b % 20 = 1 → c % 26 = 21 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 90 ∧ a + b + c = 549 ∧ b % 20 = 1 ∧ c % 26 = 21) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
