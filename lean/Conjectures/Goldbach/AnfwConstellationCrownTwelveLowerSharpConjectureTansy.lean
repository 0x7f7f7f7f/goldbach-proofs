import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.AnfwConstellationCrownTwelveLowerSharpConjectureTansy : (∀ (i j : ℕ), (i < j ∧ i ^ 1 = i ∧ j % 281 = 39 ∧ Nat.Prime i ∧ i + j = 62868 ∧ 55 * i + 77 * j = 4150982) → (55 * i + 77 * j = 4150982 ∧ i < j ∧ i ^ 1 = i) ∧ (i + j = 62868 ∧ Nat.Prime i ∧ j % 281 = 39)) := by
  intros
  simp_all
