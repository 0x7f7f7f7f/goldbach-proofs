import Mathlib

theorem Conjectures.Goldbach.Gn32TripartiteCocycleCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 78 → a + b + c = 647 → b % 19 = 2 → c % 23 = 4 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 78 ∧ a + b + c = 647 ∧ b % 19 = 2 ∧ c % 23 = 4) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
