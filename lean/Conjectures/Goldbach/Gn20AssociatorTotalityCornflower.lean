import Mathlib

theorem Conjectures.Goldbach.Gn20AssociatorTotalityCornflower : (∀ (w x : ℕ), 83 * w + 109 * x = 7275792 → x - w = 144 → Nat.Prime w → Nat.Prime x → w ≤ x → x % 509 = 291 → (Nat.Prime w ∧ w ≤ x ∧ Nat.Prime x) ∧ (83 * w + 109 * x = 7275792 ∧ x % 509 = 291 ∧ x - w = 144)) := by
  intros; tauto
