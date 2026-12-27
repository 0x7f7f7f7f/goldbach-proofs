import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDomain
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma half_moduli {x ε Q₁ Q₂ : ℝ} (hx16 : 16 ≤ x) (hε : 0 < ε)
    (hReg : Wide x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (hTwo : 2 ≤ x ^ (internalEps ε / 40)) :
    let δ := (21:ℝ) / 20 * internalEps ε
    x ^ ((1:ℝ)/2 - δ/2) ≤ Q₂ * (1/2) ∧
    Q₂ ^ 7 * ((1:ℝ)/2)^9 < x ^ 4 ∧
    Q₂ ^ 9 * (1/2) < x ^ ((32:ℝ)/7) ∧
    Q₂ * (1/2) < x ^ ((11:ℝ)/21) ∧
    y3Param x ε Q₁ Q₂ < x ^ (1 - 20*δ) / (Q₂ * (1/2)) ^ ((15:ℝ)/8) := by
  dsimp only
  have hQ2p : 0 < Q₂ := by linarith only [hReg.2.1]
  have hx1 : 1 < x := by linarith only [hx16]
  have hxPos : 0 < x := by linarith only [hx16]
  have hε1 := (internalEps_props hε).1
  obtain ⟨h1,h2,h3⟩ := sg_maynardModuliRegion_tripleDivisor_bounds hx16 hε hReg
  rw [hReg.2.2.1, one_mul] at hQlo
  rw [hReg.2.2.1, one_pow, mul_one] at h1
  rw [hReg.2.2.1, mul_one] at h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hge : x ^ ((1:ℝ)/2 - 21/20 * internalEps ε/2) * 2 ≤ Q₂ := by
      apply le_trans (mul_le_mul_of_nonneg_left hTwo (by positivity))
      rw [← Real.rpow_add hxPos]
      convert hQlo using 2
      ring
    linarith only [hge]
  · exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt h1
  · exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt h2
  · exact (mul_le_of_le_one_right hQ2p.le (by norm_num)).trans_lt h3
  · unfold y3Param
    rw [hReg.2.2.1, one_mul]
    refine lt_of_lt_of_le (div_lt_div_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith only [hε1])) (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact Real.rpow_le_rpow (by positivity) (by linarith only [hQ2p]) (by norm_num)

end
end Conjectures.Goldbach.Maynard11over21.Single
