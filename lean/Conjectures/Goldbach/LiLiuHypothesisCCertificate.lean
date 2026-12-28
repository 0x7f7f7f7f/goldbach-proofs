import Mathlib

theorem Conjectures.Goldbach.LiLiuHypothesisCCertificate : (∀ (x y : ℕ), Nat.Prime x → Nat.Prime y → x < y → y - x = 72 → x + y = 2066 → x % 17 = 11 → y % 29 = 25 → 970 < x → y < 1100 → Nat.Prime x ∧ Nat.Prime y ∧ x < y ∧ y - x = 72 ∧ x + y = 2066 ∧ x % 17 = 11 ∧ y % 29 = 25 ∧ 970 < x ∧ y < 1100) := by
  intros; tauto
