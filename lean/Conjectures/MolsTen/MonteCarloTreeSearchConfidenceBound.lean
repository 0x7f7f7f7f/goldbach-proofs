import Mathlib

theorem Conjectures.MolsTen.MonteCarloTreeSearchConfidenceBound : ∀ (q c L n : ℝ), 0 ≤ c → 0 ≤ L → 0 < n → (c * Real.sqrt (L / n)) ^ 2 = c ^ 2 * (L / n) ∧ q ≤ q + c * Real.sqrt (L / n) ∧ 0 ≤ c * Real.sqrt (L / n) := by
  intro q c L n hc hL hn
  have hnn : 0 ≤ c * Real.sqrt (L / n) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  refine ⟨?_, by linarith, hnn⟩
  calc (c * Real.sqrt (L / n)) ^ 2
      = c ^ 2 * (Real.sqrt (L / n)) ^ 2 := by ring
    _ = c ^ 2 * (L / n) := by
        rw [Real.sq_sqrt (div_nonneg hL (le_of_lt hn))]
