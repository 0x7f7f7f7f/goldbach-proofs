import Conjectures.TriangleLogSaving.Rl05.RealSign

noncomputable section
namespace Twist.RL.LocalPrice
open Osc Many Finset MeasureTheory Ruler
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {b : Base} (R : Ruler b) {K : ℕ} {S : Many.Spec K} {j : ℝ}

/-- The real discriminant gate can only reduce the absolute mass of the predictor. -/
lemma pred_dom (z : Trio) : |RL.pred R z| ≤ |R.pred z| := by
  unfold RL.pred
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

lemma pred_test : Test (RL.pred R) := by
  have hm : Measurable (RL.pred R) := by
    unfold RL.pred
    refine Measurable.ite (measurableSet_le measurable_const ?_) R.pred_meas measurable_const
    unfold discr axis
    fun_prop
  refine ⟨hm, R.test.int.abs.mono' hm.aestronglyMeasurable ?_, 2, ?_⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    exact pred_dom R z
  intro z
  rw [Real.norm_eq_abs]
  exact (pred_dom R z).trans (R.pred_le _)

lemma pred_mass : (∫ z, |RL.pred R z|) ≤ b.w (-176399) :=
  (integral_mono (pred_test R).int.abs R.test.int.abs (pred_dom R)).trans R.mass

lemma local_bill (hp : Pointwise S b j) (c : ℝ) :
    |(∫ p, RL.pred R (localJet S b j c R.s p) ∂skyLaw K) -
      (∫ x, billAt (RL.pred R) (S.bias b j x) ∂law K)| ≤ b.w (-396396) := by
  refine (localJet_price hp.ready hp.pos R.weather R.blur c (pred_test R)).trans ?_
  exact b.mul_le le_rfl (pred_mass R) (integral_nonneg fun _ => abs_nonneg _) (by decide)

def ridgeCost (a : ℝ) := ∫ z, ridge a z.2.2 * RL.pred R z

lemma ridge_weight (a : ℝ) : Integrable (fun z => ridge a z.2.2 * RL.pred R z) :=
  (pred_test R).weight (by have h := ridge_ct a; fun_prop) (fun z => ridge_le ..)

lemma ridge_price (a : ℝ) : |billAt (RL.pred R) a - ridgeCost R a| ≤ b.w (-235198) := by
  rw [billAt,ridgeCost,← integral_sub ((pred_test R).weight (dens_meas a) (dens_le _))
    (ridge_weight R a),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (R.test.int.abs.const_mul (b.w (-58799)))
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (pred_dom R z) (abs_nonneg _)).trans
    by_cases h : R.pred z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (R.ridge_close h a) (abs_nonneg _)
  rw [integral_const_mul]
  exact b.mul_le le_rfl R.mass (integral_nonneg fun _ => abs_nonneg _) (by decide)

/-- Integrating just the nonnegative half of the sign kernel changes the sign of the price. -/
def halfBand (t : ℝ) := if 0 ≤ t then R.band t else 0

lemma half_int : (∫ t, halfBand R t) = -RL.pay R := by
  let f := (Set.Icc 0 ((R.L*R.q)^2)).indicator signAt
  have he : halfBand R = fun t => f (R.L^2*t) := by
    funext t
    have h : R.L^2*t ∈ Set.Icc 0 ((R.L*R.q)^2) ↔ 0 ≤ t ∧ t ≤ R.q^2 := by
      rw [Set.mem_Icc,mul_pow,mul_nonneg_iff_of_pos_left (pow_pos R.Lp 2),
        mul_le_mul_iff_right₀ (pow_pos R.Lp 2)]
    by_cases ht : 0 ≤ t
    · have hn : -(R.q^2) ≤ t := (neg_nonpos.mpr (sq_nonneg _)).trans ht
      simp only [halfBand,if_pos ht,Ruler.band,f,Set.indicator,h,Set.mem_Icc,hn,ht,ite_true,true_and]
    simp only [halfBand,if_neg ht,f,Set.indicator,h,ht,false_and,ite_false]
  rw [he,Measure.integral_comp_mul_left f,abs_of_pos (inv_pos.mpr (pow_pos R.Lp 2)),smul_eq_mul]
  unfold f
  rw [integral_indicator measurableSet_Icc,RL.pay,mul_neg,neg_neg]
  rfl

lemma half_discr (B C : ℝ) :
    (∫ A, halfBand R (discr (A,B,C))) = (|C|/2) * (-RL.pay R) := by
  have he (A : ℝ) : discr (A,B,C) = (-B/C)^2+(-2/C)*A := by
    simp only [discr,axis]; ring
  simp_rw [he]
  rw [affine_int,half_int,inv_div,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma half_A (B C : ℝ) :
    (∫ A, RL.pred R (A,B,C)) =
      (2*R.lock C*bell (axis (0,B,C)/R.q))*(|C|/2*(-RL.pay R)) := by
  rw [← half_discr R B C,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun A => ?_
  dsimp only
  unfold RL.pred halfBand
  split
  · rfl
  rw [mul_zero]

lemma half_B (C : ℝ) :
    (∫ B : ℝ, ∫ A : ℝ, RL.pred R (A,B,C)) = R.q*(-RL.pay R)*(R.lock C*C^2) := by
  simp_rw [half_A]
  rw [integral_mul_const,integral_const_mul,R.axis_int]
  conv_rhs => rw [← sq_abs C]
  ring

lemma ridge_eq (a : ℝ) :
    ridgeCost R a = (-RL.fee R) * (Real.exp (-(a^2/2)) * R.cropped a) := by
  have he : ridgeCost R a = R.q*(-RL.pay R) * ∫ C : ℝ, ridge a C*(R.lock C*C^2) := by
    rw [ridgeCost,← rev_eq (ridge_weight R a),revRows]
    simp_rw [integral_const_mul (μ := (volume : Measure ℝ)),half_B]
    simp_rw [mul_left_comm (ridge _ _) (R.q*(-RL.pay R))]
    rw [integral_const_mul]
  rw [he,R.ridge_as,RL.fee]
  ring

end Twist.RL.LocalPrice
end
