import Mathlib

theorem Conjectures.Goldbach.RedARoughFifthThreeFactorAfterFirstBandCertificate : (∀ (m a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → 5 ≤ a → m = a * b * c → 300 ≤ m → Odd m → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ 5 ≤ a ∧ m = a * b * c ∧ 300 ≤ m ∧ Odd m) := by
  intro m a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
