import Mathlib

theorem Conjectures.Goldbach.Gn18CubicSpringMagnolia : (∀ (s t : ℕ), Nat.Prime s → Nat.Prime t → 0 < s → 89 * s + 115 * t = 7860156 → s < t → t % 571 = 336 → (Nat.Prime s ∧ Nat.Prime t ∧ s < t ∧ 0 < s) ∧ (89 * s + 115 * t = 7860156 ∧ t % 571 = 336)) := by
  intros; tauto
