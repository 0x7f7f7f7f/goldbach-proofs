import Mathlib

theorem Conjectures.Goldbach.Hpb18sGroupCodeEvenDouble : (∀ (f g : ℕ), ((14 * f + 12 * g) % 59 = 54 ∧ Nat.Prime g ∧ 30 * f - 14 * g = 383944 ∧ Nat.Prime f ∧ g - f = 92 ∧ g % 97 = 16) → g - f = 92 ∧ Nat.Prime f ∧ g % 97 = 16 ∧ Nat.Prime g ∧ 30 * f - 14 * g = 383944 ∧ Even (f + f) ∧ (14 * f + 12 * g) % 59 = 54) := by
  intro f g h
  exact ⟨h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.1, h.2.2.1, ⟨f, rfl⟩, h.1⟩
