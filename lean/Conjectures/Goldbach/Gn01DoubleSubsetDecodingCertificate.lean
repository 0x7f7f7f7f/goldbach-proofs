import Mathlib

theorem Conjectures.Goldbach.Gn01DoubleSubsetDecodingCertificate : (∀ (c d : ℕ), d - c = 56 → 11390 < c → Nat.Prime c → d % 41 = 28 → Nat.Prime d → c % 29 = 14 → d > c → 22878 = c + d → (c % 29 = 14 ∧ Nat.Prime d ∧ 11390 < c) ∧ (d - c = 56 ∧ Nat.Prime c ∧ d % 41 = 28 ∧ d > c ∧ 22878 = c + d)) := by
  intros; tauto
