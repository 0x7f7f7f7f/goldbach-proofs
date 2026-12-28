import Mathlib

theorem Conjectures.Goldbach.Anon05DiffTotalDistinctCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 7 → c - b = 7 → Nat.Prime a → Nat.Prime c → Odd a → Odd c → a + b + c = 30 → a < b ∧ b < c ∧ b - a = 7 ∧ c - b = 7 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd a ∧ Odd c ∧ a + b + c = 30) := by
  intro a b c hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
