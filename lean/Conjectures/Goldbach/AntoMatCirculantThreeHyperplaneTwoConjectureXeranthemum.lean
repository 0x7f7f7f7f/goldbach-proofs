import Mathlib

theorem Conjectures.Goldbach.AntoMatCirculantThreeHyperplaneTwoConjectureXeranthemum : (∀ (f g : ℕ), (107 * f - 85 * g = 692336 ∧ Nat.Prime f ∧ g - f = 138 ∧ g % 307 = 213 ∧ (43 * f + 36 * g) % 179 = 176 ∧ Nat.Prime g ∧ 1 ≤ f) → (Nat.Prime g ∧ 1 ≤ f ∧ (43 * f + 36 * g) % 179 = 176 ∧ g - f = 138) ∧ (g % 307 = 213 ∧ Nat.Prime f ∧ 107 * f - 85 * g = 692336)) := by
  intro f g h
  exact ⟨⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.1, h.1⟩⟩
