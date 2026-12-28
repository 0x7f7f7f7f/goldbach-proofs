import Mathlib

theorem Conjectures.Goldbach.AlgfRealZsqrtTwoTpBinaryConjectureBinaryNote : (∀ (y z : ℕ), (z - y = 92 ∧ z % 71 = 10 ∧ Nat.Prime y ∧ y > 19630 ∧ Nat.Prime z ∧ (8 * y + 3 * z) % 59 = 35 ∧ 9 * y + 7 * z = 316276) → (9 * y + 7 * z = 316276 ∧ y > 19630 ∧ Nat.Prime z ∧ z % 71 = 10) ∧ (Nat.Prime y ∧ z - y = 92 ∧ (8 * y + 3 * z) % 59 = 35)) := by
  intro y z h
  exact ⟨⟨h.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.1⟩, ⟨h.2.2.1, h.1, h.2.2.2.2.2.1⟩⟩
