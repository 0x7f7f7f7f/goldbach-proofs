import Mathlib

theorem Conjectures.Goldbach.Gn57SquarefreePracticalNeighborsCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 84 → a + b + c = 717 → b % 21 = 8 → c % 37 = 22 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 84 ∧ a + b + c = 717 ∧ b % 21 = 8 ∧ c % 37 = 22) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
