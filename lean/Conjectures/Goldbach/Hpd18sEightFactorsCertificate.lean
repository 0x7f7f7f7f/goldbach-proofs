import Mathlib

theorem Conjectures.Goldbach.Hpd18sEightFactorsCertificate : (∀ (p q : ℕ), q - p = 88 → q % 41 = 13 → Nat.Prime p → p + q = 19290 → 9580 < p → Nat.Prime q → p % 29 = 2 → p < q → (q % 41 = 13 ∧ p < q) ∧ (p + q = 19290 ∧ Nat.Prime p ∧ 9580 < p) ∧ (p % 29 = 2 ∧ Nat.Prime q ∧ q - p = 88)) := by
  intros; tauto
