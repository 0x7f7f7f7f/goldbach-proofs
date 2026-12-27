import Mathlib
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Finish
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseCostLaws

theorem Conjectures.Cuts.Refute9d23e16de781e80561548adf : ¬ (by
  classical
  exact
    let IsPisot := fun θ : ℝ => 1 < θ ∧ IsIntegral ℤ θ ∧ ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1
    ∀ α : ℝ, IsPisot α → 2 < α →
    let point := fun ε : ℕ → Bool => (α - 1) * tsum (fun k : ℕ => (if ε k then (1 : ℝ) else 0) * α⁻¹ ^ (k + 1))
    ∀ ξ ∈ Set.range point, ¬ (∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 →
    Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter (fun m => Int.fract (ξ * α ^ (m + 1)) ∈ Set.Icc c d)).card : ℝ) / (n : ℝ)) Filter.atTop (nhds ((d - c) / (1 - 0))))) := by
  exact P61.refute_of_laws P61.Base.PhaseCost.exists_laws
