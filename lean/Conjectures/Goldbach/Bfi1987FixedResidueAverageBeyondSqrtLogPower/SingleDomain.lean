import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTools
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeIIPart1
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart1
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DecompositionPart1
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg_maynardModuliRegion_smallTypeII_bounds {x ε Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hReg : Wide x ε Q₁ Q₂) :
    Q₁ * Q₂ < x ^ ((11 : ℝ) / 21 - (200 / 21) * ε) ∧
    Q₁ ^ 23 * Q₂ ^ 31 < x ^ ((271 : ℝ) / 17 - (22600 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 2 < x ^ ((19 : ℝ) / 17 - (700 / 17) * ε) ∧
    Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((35 : ℝ) / 17 - (2900 / 17) * ε) ∧
    Q₁ ^ 7 * Q₂ ^ 4 < x ^ ((7 : ℝ) / 3 - (175 / 3) * ε) := by
  rw [hReg.2.2.1]
  simp only [one_pow, one_mul]
  have h1 := Band.small
  have h2 := hReg.2.2.2.1.1
  refine ⟨hReg.2.2.2.1.2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt
    (by linarith only [hx16]) (by linarith only [h1,h2])), ?_, ?_, ?_, ?_⟩
  all_goals
    apply single_power _ hx16 hReg
    push_cast
    linarith only [h1,h2]


lemma sg_maynardModuliRegion_tripleDivisor_bounds {x ε Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hε : 0 < ε) (hReg : Wide x ε Q₁ Q₂) :
    Q₂ ^ 7 * Q₁ ^ 9 < x ^ 4 ∧
    Q₂ ^ 9 * Q₁ < x ^ ((32 : ℝ) / 7) ∧
    Q₂ * Q₁ < x ^ ((11 : ℝ) / 21) := by
  rw [hReg.2.2.1]
  simp only [one_pow, mul_one]
  have h1 := Band.small
  refine ⟨?_, single_power 9 hx16 hReg (by push_cast; linarith only [h1]),
    hReg.2.2.2.1.2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt
      (by linarith only [hx16]) (by linarith only [h1]))⟩
  rw [← Real.rpow_natCast x 4]
  exact single_power 7 hx16 hReg (by push_cast; linarith only [h1])


lemma sg_h5Decomposition_maynardModuliRegion_mono_eps {x ε ε_lo Q₁ Q₂ : ℝ} (hx1 : 1 ≤ x)
    (hle : ε_lo ≤ ε) (hReg : Wide x ε Q₁ Q₂) :
    Wide x ε_lo Q₁ Q₂ := by
  exact ⟨hReg.1,hReg.2.1,hReg.2.2.1,⟨hle.trans hReg.2.2.2.1.1,hReg.2.2.2.1.2⟩,
    hReg.2.2.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hle]))⟩


end
end Conjectures.Goldbach.Maynard11over21.Single
