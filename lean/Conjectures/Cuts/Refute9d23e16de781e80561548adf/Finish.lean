import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitStationaryDensity
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitMix
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Weyl.Chapter1
/-
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Adapted statement from google-deepmind/formal-conjectures
3bc39c3ca064f803f3c959ece04039846e6b3b33
FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean
-/

namespace P61

theorem Base.DensityLaws.exists_uniform {B : Base} (h : B.DensityLaws) :
    ∃ w : ℕ → Bool, IsEquidistributedModuloOne
      (fun n => point B.α w * B.α ^ (n + 1)) := by
  obtain ⟨w, hw⟩ := join_words h.finiteLaws.goodMixtures.goodWords
  refine ⟨w, (Bugeaud.theorem_1_2_weyl _).mpr ?_⟩
  have phase (m : ℤ) (t : ℝ) :
      e ((m : ℝ) * t) = Complex.exp (2 * Real.pi * Complex.I * m * t) := by
    unfold e
    congr 1
    push_cast
    ring
  simp only [phase] at hw
  exact hw

theorem refute_of_laws (h : ∃ B : Base, B.DensityLaws) : ¬ (by
  classical
  exact
    let IsPisot := fun θ : ℝ => 1 < θ ∧ IsIntegral ℤ θ ∧ ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1
    ∀ α : ℝ, IsPisot α → 2 < α →
    let point := fun ε : ℕ → Bool => (α - 1) * tsum (fun k : ℕ => (if ε k then (1 : ℝ) else 0) * α⁻¹ ^ (k + 1))
    ∀ ξ ∈ Set.range point, ¬ (∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc (0 : ℝ) 1 →
    Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter (fun m => Int.fract (ξ * α ^ (m + 1)) ∈ Set.Icc c d)).card : ℝ) / (n : ℝ)) Filter.atTop (nhds ((d - c) / (1 - 0))))) := by
  intro hall
  obtain ⟨B, hB⟩ := h
  obtain ⟨w, hw⟩ := hB.exists_uniform
  exact hall B.α B.isPisot B.alpha_gt_two (point B.α w) ⟨w, rfl⟩ hw

end P61
