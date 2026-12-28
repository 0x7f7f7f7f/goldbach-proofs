import Mathlib

theorem Conjectures.Goldbach.AlgfGringLemoineDownwardAnchorConjectureAnchorNote : (∀ (e f : ℕ), (f - e = 84 ∧ (11 * e + 4 * f) % 53 = 50 ∧ Nat.Prime e ∧ f < 20578 ∧ 5 * e + 14 * f = 388643 ∧ Nat.Prime f ∧ e % 67 = 25) → f < 20578 ∧ Nat.Prime f ∧ e % 67 = 25 ∧ Nat.Prime e ∧ (11 * e + 4 * f) % 53 = 50 ∧ 5 * e + 14 * f = 388643 ∧ f - e = 84) := by
  intros; tauto
