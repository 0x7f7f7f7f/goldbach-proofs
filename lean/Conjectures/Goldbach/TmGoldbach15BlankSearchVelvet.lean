import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

theorem Conjectures.Goldbach.TmGoldbach15BlankSearchVelvet : (∀ (r s : ℕ), (s % 89 = 56 ∧ Nat.Prime s ∧ r ^ 1 = r ∧ Nat.Prime r ∧ 59 * r - 37 * s = 577094 ∧ (22 * r + 15 * s) % 67 = 49 ∧ s - r = 96) → s - r = 96 ∧ (22 * r + 15 * s) % 67 = 49 ∧ Nat.Prime r ∧ s % 89 = 56 ∧ Nat.Prime s ∧ r ^ 1 = r ∧ 59 * r - 37 * s = 577094) := by
  intro r s h1
  exact ⟨h1.2.2.2.2.2.2, ⟨h1.2.2.2.2.2.1, ⟨h1.2.2.2.1, ⟨h1.1, ⟨h1.2.1, ⟨h1.2.2.1, h1.2.2.2.2.1⟩⟩⟩⟩⟩⟩
