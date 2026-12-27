import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleGrh
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDecompositionB
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from the following Apache-2.0 modules by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Decomposition
-/

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

theorem single_prime_of_engines
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    (hZhang : Central) (hSmooth : LemmaTripleSmoothHyp)
    (hComb : LemmaTripleCombinedHyp) (hTD : PropTripleDivisorHyp) :
    SinglePrimeHyp := by
  intro a ha ε A hε hA
  obtain ⟨hε1Pos, _, _⟩ := internalEps_props hε
  obtain ⟨C_sm, hCsmPos, hSmall⟩ :=
    single_interval_small hGRH a ha (internalEps ε / 10) A (by positivity) hA
  obtain ⟨C_lg, hClgPos, hLarge⟩ :=
    sg28_thm11_prime_interval_large_Q_of_engines hGRH hFouvry hSmallDiv hZhang hSmooth hComb hTD ha hε hA
  refine ⟨max C_sm C_lg, lt_of_lt_of_le hCsmPos (le_max_left _ _), fun x Q₁ Q₂ hx16 hReg L U hL hU => ?_⟩
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hQ : Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - internalEps ε / 20)
  · have hQ' : Q₁ * Q₂ ≤ x ^ ((1 : ℝ) / 2 - (internalEps ε / 10) / 2) := by
      simpa only [show (internalEps ε / 10) / 2 = internalEps ε / 20 by ring] using hQ
    exact (hSmall x Q₁ Q₂ hx16 hReg.1 hReg.2.1 hQ' L U hL hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_sm C_lg) hxPos.le) (Real.rpow_nonneg hlogPos.le A))
  · have hEqAbs : ∀ q : ℕ, |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a q p| =
        ‖∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightC a q p‖ := fun q => by
      dsimp only [apWeightC]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hEqAbs]
    exact (hLarge x Q₁ Q₂ L U hx16 hReg (le_of_not_ge hQ) hL hU).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_sm C_lg) hxPos.le) (Real.rpow_nonneg hlogPos.le A))

end Conjectures.Goldbach.Maynard11over21.Single
