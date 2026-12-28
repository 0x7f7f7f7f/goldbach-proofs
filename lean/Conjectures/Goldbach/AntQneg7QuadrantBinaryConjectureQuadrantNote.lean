import Mathlib

theorem Conjectures.Goldbach.AntQneg7QuadrantBinaryConjectureQuadrantNote : (∀ (i j : ℕ), ((12 * i + 7 * j) % 59 = 5 ∧ j - i = 88 ∧ Nat.Prime i ∧ j % 83 = 14 ∧ i > 20490 ∧ Nat.Prime j ∧ 16 * i - 9 * j = 143359) → (Nat.Prime i ∧ i > 20490 ∧ 16 * i - 9 * j = 143359 ∧ Nat.Prime j) ∧ (j % 83 = 14 ∧ j - i = 88 ∧ (12 * i + 7 * j) % 59 = 5)) := by
  intros; tauto
