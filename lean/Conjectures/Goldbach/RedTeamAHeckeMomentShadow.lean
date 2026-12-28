import Mathlib
import Conjectures.Goldbach.ThetaFiberProjection
import Conjectures.Goldbach.ReflectionEnergy
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalAsymptoticRange
-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Goldbach.RedTeamAHeckeMomentShadow : (
by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k
) := by
  exact HeckeResearch.Scales.all_large
