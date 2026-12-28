import Mathlib

theorem Conjectures.Goldbach.Gn04AffineLineBlockerCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 14 → c - b = 12 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 199 → a % 7 = 4 → a < b ∧ b < c ∧ b - a = 14 ∧ c - b = 12 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 199 ∧ a % 7 = 4) := by
  classical
  intro a b c hab hbc hba hcb ha hc hb hsum hmod
  refine ⟨hab, hbc, hba, hcb, ha, hc, hb, hsum, hmod⟩
