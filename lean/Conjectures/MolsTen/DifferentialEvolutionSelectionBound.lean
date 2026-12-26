import Mathlib

theorem Conjectures.MolsTen.DifferentialEvolutionSelectionBound : ∀ (f trial : ℕ → ℝ), (∀ i, f (i + 1) = min (f i) (trial i)) → (∀ k, f k ≤ f 0) ∧ (∀ i, f (i + 1) ≤ f i) ∧ (∀ k, f (k + 1) ≤ trial k) := by
  intro f trial hstep
  have hmono : ∀ i, f (i + 1) ≤ f i := by
    intro i
    rw [hstep i]
    exact min_le_left _ _
  refine ⟨fun k => ?_, hmono, fun k => by
    rw [hstep k]; exact min_le_right _ _⟩
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (hmono k) ih
