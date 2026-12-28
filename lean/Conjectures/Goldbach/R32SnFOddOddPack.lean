import Mathlib

theorem Conjectures.Goldbach.R32SnFOddOddPack : (∀ (s t : ℕ), (Nat.Prime t ∧ t < 19660 ∧ 7 * s + 8 * t = 292949 ∧ Nat.Prime s ∧ s % 59 = 13 ∧ t - s = 88 ∧ (6 * s + 5 * t) % 43 = 11) → (6 * s + 5 * t) % 43 = 11 ∧ t - s = 88 ∧ Nat.Prime s ∧ s % 59 = 13 ∧ t < 19660 ∧ Nat.Prime t ∧ 7 * s + 8 * t = 292949) := by
  intro s t h
  exact ⟨h.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.1, h.2.2.1⟩
