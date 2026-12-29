import Mathlib

theorem Conjectures.Goldbach.Gn10HaarEnergyPoppy : (∀ (w x : ℕ), 91 * w + 117 * x = 8138624 → x - w = 144 → Nat.Prime w → Nat.Prime x → w + 1 ≠ w → x % 593 = 53 → (Nat.Prime w ∧ w + 1 ≠ w ∧ Nat.Prime x) ∧ (91 * w + 117 * x = 8138624 ∧ x % 593 = 53 ∧ x - w = 144)) := by
  intros; aesop
