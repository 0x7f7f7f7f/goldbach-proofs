import Mathlib

theorem Conjectures.Goldbach.Gn12AnnularBypassJasmine : (∀ (w x : ℕ), 87 * w + 113 * x = 7676872 → x - w = 144 → Nat.Prime w → Nat.Prime x → w ^ 1 = w → x % 563 = 163 → (Nat.Prime w ∧ w ^ 1 = w ∧ Nat.Prime x) ∧ (87 * w + 113 * x = 7676872 ∧ x % 563 = 163 ∧ x - w = 144)) := by
  intros; tauto
