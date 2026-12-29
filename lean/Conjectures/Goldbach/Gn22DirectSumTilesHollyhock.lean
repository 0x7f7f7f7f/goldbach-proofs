import Mathlib

theorem Conjectures.Goldbach.Gn22DirectSumTilesHollyhock : (∀ (y z : ℕ), (Nat.Prime y ∧ 141 * y - 119 * z = 807050 ∧ (60 * y + 53 * z) % 271 = 72 ∧ y < z + 1 ∧ y % 487 = 451 ∧ z - y = 144 ∧ Nat.Prime z) → (Nat.Prime y ∧ Nat.Prime z ∧ z - y = 144 ∧ y < z + 1) ∧ (141 * y - 119 * z = 807050 ∧ y % 487 = 451 ∧ (60 * y + 53 * z) % 271 = 72)) := by
  intro y z h
  exact ⟨⟨h.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.1, h.2.2.1⟩⟩
