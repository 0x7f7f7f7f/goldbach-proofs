import Mathlib

theorem Conjectures.Goldbach.Gn13StreamDelayPrimrose : (∀ (y z : ℕ), (Nat.Prime y ∧ 159 * y - 137 * z = 845246 ∧ (69 * y + 62 * z) % 331 = 158 ∧ y < y + 1 ∧ y % 599 = 382 ∧ z - y = 144 ∧ Nat.Prime z) → (Nat.Prime y ∧ Nat.Prime z ∧ z - y = 144 ∧ y < y + 1) ∧ (159 * y - 137 * z = 845246 ∧ y % 599 = 382 ∧ (69 * y + 62 * z) % 331 = 158)) := by
  intro y z h
  exact ⟨⟨h.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.1, h.2.2.1⟩⟩
