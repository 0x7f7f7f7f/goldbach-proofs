import Mathlib

theorem Conjectures.Goldbach.Gs08AdversarialPhasesPhaseRecord : (∀ (r t : ℕ), t % 53 = 1 → (4 * r + 3 * t) % 41 = 25 → Nat.Prime t → 6 * t - 5 * r = 16321 → Nat.Prime r → r > 15738 → r + t = 31718 → (r + t = 31718 ∧ Nat.Prime r) ∧ (r > 15738 ∧ t % 53 = 1 ∧ (4 * r + 3 * t) % 41 = 25 ∧ Nat.Prime t ∧ 6 * t - 5 * r = 16321)) := by
  intros; tauto
