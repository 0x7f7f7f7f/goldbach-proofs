import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleCover
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

lemma log_smaller (T : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^T ≤ x^c := by
  have h := (isLittleO_log_rpow_rpow_atTop T hc).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx

def totalPsi (a : ℤ) (x Q : ℝ) :=
  ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), |psiDisc a x q|

variable [band : Band]

lemma prime_power_small (a : ℤ) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ,
      1 ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + Band.radius/100) →
      ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |thetaDisc a x q - psiDisc a x q| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,x₀,hx₀,h⟩ := sum_abs_thetaDisc_sub_psiDisc_q1q2_le a
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀,log_smaller (A+10) (by norm_num : (0:ℝ)<1/4)]
    with x hx hL
  have hx16 := hx₀.trans hx
  have hxPos : 0 < x := by linarith only [hx16]
  have hl := Real.log_pos (show 1 < x by linarith only [hx16])
  intro Q hQ1 hQ
  have hprod : 1*Q ≤ x ^ ((3:ℝ)/4) := by
    rw [one_mul]
    exact hQ.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hx16]) (by linarith only [Band.small]))
  have he := h x 1 Q hx le_rfl hQ1 hprod
  rw [Nat.floor_one,show Finset.Icc 1 1 = ({1}:Finset ℕ) by simp,
    coprime_one_filter,sum_singleton] at he
  simp only [one_mul] at he
  apply he.trans
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl A)]
  have he' : (Real.log x)^10 * (Real.log x)^A = (Real.log x)^(A+10) := by
    rw [show (A+10:ℝ) = ((10:ℕ):ℝ) + A by push_cast; ring,Real.rpow_add hl,Real.rpow_natCast]
  calc
    _ = C*x^((3:ℝ)/4)*((Real.log x)^10 * (Real.log x)^A) := by ring
    _ ≤ C*x^((3:ℝ)/4)*x^((1:ℝ)/4) :=
      mul_le_mul_of_nonneg_left (he'.le.trans hL) (by positivity)
    _ = C*x := by rw [mul_assoc,← Real.rpow_add hxPos]; norm_num

lemma large_psi (hPrime : SinglePrimeHyp) {a : ℤ} (ha : a ≠ 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      totalPsi a x (x^((1:ℝ)/2) * (Real.log x)^B) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,x₀,hx₀,h⟩ := theta_all hPrime ha hA
  obtain ⟨C',hC',h'⟩ := prime_power_small a A
  refine ⟨C+C',by positivity,?_⟩
  have hb : 0 < Band.radius/100 := div_pos Band.pos (by norm_num)
  filter_upwards [eventually_ge_atTop x₀,h',log_smaller B hb] with x hx hp hL
  have hx16 := hx₀.trans hx
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hlog : 1 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 16) hx16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  let Q := x^((1:ℝ)/2) * (Real.log x)^B
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num)) (Real.one_le_rpow hlog hB.le)
  have hQ' : Q ≤ x^((1:ℝ)/2 + Band.radius/100) := by
    rw [Real.rpow_add (by linarith only [hx1] : 0 < x)]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hpt (q : ℕ) :
      |psiDisc a x q| ≤ |thetaDisc a x q| + |thetaDisc a x q - psiDisc a x q| := by
    simpa only [sub_sub_cancel] using abs_sub (thetaDisc a x q) (thetaDisc a x q - psiDisc a x q)
  unfold totalPsi
  apply (sum_le_sum (fun q _ => hpt q)).trans
  rw [sum_add_distrib,add_mul,add_div]
  exact add_le_add (h x Q hx hQ hQ') (hp Q hQ hQ')

end Conjectures.Goldbach.Maynard11over21.Single
