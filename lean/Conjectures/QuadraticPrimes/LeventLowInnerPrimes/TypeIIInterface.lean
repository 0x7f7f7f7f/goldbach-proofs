import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

noncomputable section

open Filter MeasureTheory Set
open scoped Topology SchwartzMap Classical
open Conjectures.QuadraticPrimes.LpfBaselineDensity

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Shared Wave 3-4 Interface: Exact statement of R4 Theorem 1 (extended squarefree short-edge
  Type II dispersion with smooth modulus weight fsixWindowWeight (5/4) P (u * q)).
  Consumed by SieveTransferBridge to prove innerLowSum <= (3/25) * innerBudget,
  and proved by TypeIIClosure from PairOrbitSpectral + ExtendedSquarefreeTypeII +
  ProjectivePhysicalLift + FareyPositiveFactorization + CorrelationReference.
-/

/-- R4 Theorem 1 (Eq. (1)-(3)) in dyadic squarefree short-edge form with unit-bounded
    complex coefficients (directly compatible with cyclic Fourier rank separation). -/
def ExtendedSquarefreeTypeIIHypothesis : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    ∀ (w : 𝓢(ℝ, ℂ)), Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2 →
      ∃ (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
        ∀ᶠ x : ℕ in Filter.atTop,
          ∀ (P U Q : ℝ),
            (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (6 / 5 : ℝ) →
            1 ≤ U → 1 ≤ Q →
            P / 4 ≤ U * Q → U * Q ≤ 4 * P →
            (x : ℝ) ^ δ * (P / (x : ℝ)) ≤ Q →
            Q ^ 2 * (P / (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ (1 - δ) →
            U ≤ (x : ℝ) ^ (1 - δ) →
            ∀ (α β : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) → (∀ q, ‖β q‖ ≤ 1) →
              ‖∑ u ∈ Finset.Ico ⌈U⌉₊ ⌈2 * U⌉₊,
                ∑ q ∈ (Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter Squarefree,
                  α u * β q *
                    ((fsixWindowWeight (5 / 4) P (u * q) : ℝ) : ℂ) *
                    (((LpfBaselineRootPhases.smoothedCount w (x : ℝ) (u * q)).re
                      - ((∫ t, (w t).re) * (x : ℝ)) * (rho (u * q) : ℝ) / ((u * q : ℕ) : ℝ)) : ℂ)‖
                ≤ C * (x : ℝ) ^ (1 - σ)

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
