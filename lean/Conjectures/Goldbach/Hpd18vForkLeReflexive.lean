import Mathlib

theorem Conjectures.Goldbach.Hpd18vForkLeReflexive : (∀ (j k : ℕ), (j % 83 = 5 ∧ k - j = 102 ∧ Nat.Prime j ∧ (16 * j + 13 * k) % 71 = 52 ∧ Nat.Prime k ∧ 33 * j - 18 * k = 364269) → Nat.Prime j ∧ 33 * j - 18 * k = 364269 ∧ Nat.Prime k ∧ (16 * j + 13 * k) % 71 = 52 ∧ k - j = 102 ∧ j % 83 = 5 ∧ j ≤ j) := by
  rintro j k ⟨a,b,c,d,e,f⟩
  exact ⟨c,f,e,d,b,a,le_rfl⟩
