import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.QuadSquareCentersLinkedNormPairsNormPack : (∀ (h i : ℕ), (h % 73 = 60 ∧ Nat.Prime h ∧ h > 19176 ∧ i - h = 74 ∧ (5 * h + 9 * i) % 61 = 1 ∧ Nat.Prime i ∧ 8 * h - 3 * i = 96073) → (Nat.Prime i ∧ (5 * h + 9 * i) % 61 = 1) ∧ (8 * h - 3 * i = 96073 ∧ Nat.Prime h ∧ h > 19176 ∧ i - h = 74 ∧ h % 73 = 60)) := by
  intros
  simp_all
