import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleBase
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from the following Apache-2.0 modules by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
-/

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
variable [band : Band]

def SinglePrimeHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A : ℝ), 0 < ε → 0 < A →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q₁ Q₂ : ℝ), 16 ≤ x →
          Wide x ε Q₁ Q₂ →
          ∀ (L U : ℕ), ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
            ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
              C * x / (Real.log x) ^ A

def UpperModuli (x ε Q₁ Q₂ : ℝ) : Prop :=
  1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ Q₁ = 1 ∧ 100*ε ≤ Band.radius ∧ Q₂ ≤ x^((1:ℝ)/2 + ε)

lemma upper_product {x ε Q₁ Q₂ : ℝ} (hx : 3 ≤ x)
    (hReg : UpperModuli x ε Q₁ Q₂) :
    Q₁*Q₂ < x ^ ((11:ℝ)/21) := by
  rw [hReg.2.2.1,one_mul]
  exact hReg.2.2.2.2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt
    (by linarith only [hx]) (by linarith only [Band.small,hReg.2.2.2.1]))

lemma upper_scale {x y ε B Q₁ Q₂ : ℝ}
    (hx16 : 16 ≤ x) (hy16 : 16 ≤ y) (hB : 0 < B)
    (hReg : UpperModuli x ε Q₁ Q₂)
    (hLogPow : (Real.log x) ^ (10 * B) ≤ x ^ (50 * ε))
    (hyLo : x / (Real.log x) ^ B ≤ y) :
    Wide y Band.radius Q₁ Q₂ := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe1 : 1 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let c := (1:ℝ)/2 + Band.radius
  have hc : 0 < c := by dsimp [c]; linarith only [Band.pos]
  have hden : ((Real.log x)^B)^c ≤ x ^ (50*ε) := by
    rw [← Real.rpow_mul hlogPos.le]
    refine (Real.rpow_le_rpow_of_exponent_le hlogGe1 ?_).trans hLogPow
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right (by dsimp [c]; linarith only [Band.small]) hB.le
  have hQ : Q₂ ≤ y ^ c := by
    calc
      _ ≤ x^((1:ℝ)/2 + ε) := hReg.2.2.2.2
      _ ≤ x^(c - 50*ε) := Real.rpow_le_rpow_of_exponent_le
        (by linarith only [hx16]) (by dsimp [c]; linarith only [Band.pos,hReg.2.2.2.1])
      _ = x^c / x^(50*ε) := Real.rpow_sub hxPos _ _
      _ ≤ x^c / ((Real.log x)^B)^c := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (x/(Real.log x)^B)^c := (Real.div_rpow hxPos.le (by positivity) _).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hyLo hc.le
  refine ⟨hReg.1,hReg.2.1,hReg.2.2.1,⟨le_rfl,hQ⟩,?_⟩
  rw [hReg.2.2.1,one_pow,one_mul]
  have hh := pow_le_pow_left₀ (by linarith only [hReg.2.1]) hQ 19
  rw [← Real.rpow_natCast (y^c) 19,← Real.rpow_mul (by linarith only [hy16] : 0 ≤ y)] at hh
  exact hh.trans_lt (Real.rpow_lt_rpow_of_exponent_lt
    (by linarith only [hy16]) (by dsimp [c]; push_cast; linarith only [Band.small]))

lemma first_floor {Q : ℝ} {q : ℕ} (hQ : 1 ≤ Q) (hq : q ∈ firstDyad Q) :
    q ≤ ⌊2*Q⌋₊ := by
  unfold firstDyad at hq
  split at hq
  · rw [mem_singleton.mp hq]
    exact Nat.le_floor (by push_cast; linarith)
  · exact (mem_Ioc.mp hq).2

end Conjectures.Goldbach.Maynard11over21.Single
