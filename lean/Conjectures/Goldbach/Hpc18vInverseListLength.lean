import Mathlib

theorem Conjectures.Goldbach.Hpc18vInverseListLength : (∀ (h i : ℕ), h < i → (15 * h + 10 * i) % 61 = 53 → 19 * h + 31 * i = 1214064 → Nat.Prime h → h + i = 48540 → (15 * h + 10 * i) % 61 = 53 ∧ [h, i].length = 2 ∧ Nat.Prime h ∧ h + i = 48540 ∧ 19 * h + 31 * i = 1214064 ∧ h < i) := by
  intro h i h1 h2 h3 h4 h5
  exact ⟨h2, rfl, h4, h5, h3, h1⟩
