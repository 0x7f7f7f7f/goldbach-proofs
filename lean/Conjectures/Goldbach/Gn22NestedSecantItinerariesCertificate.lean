import Mathlib

theorem Conjectures.Goldbach.Gn22NestedSecantItinerariesCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 62 → a + b + c = 593 → b % 17 = 10 → c % 13 = 8 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 62 ∧ a + b + c = 593 ∧ b % 17 = 10 ∧ c % 13 = 8) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
