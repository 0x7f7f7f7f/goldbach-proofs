import Conjectures.TriangleLogSaving.Rl05.LocalPriceRidge

noncomputable section
namespace Twist.RL.LocalPrice
open Osc Many Finset MeasureTheory Ruler
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {b : Base} {R : Ruler b} {K : ℕ} {S : Many.Spec K} {j : ℝ}

/-- A global bound, so the Gaussian weight controls the crop even at large bias. -/
lemma exp_weight (hr : Rich b) (a : ℝ) :
    Real.exp (-(a^2/2)) * (1+|a|)^402 ≤ b.w 402 := by
  let d := a^2/2/402
  have hd : 1+|a| ≤ 804 * Real.exp d := by
    have he := Real.add_one_le_exp (a^2/2/402)
    unfold d
    nlinarith [sq_nonneg (|a|-1),sq_abs a,sq_nonneg a]
  have hh := pow_le_pow_left₀ (by positivity) hd 402
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  rw [mul_pow,← Real.exp_nat_mul,mul_left_comm,← Real.exp_add]
  have hz : -(a^2/2)+(402:ℝ)*d = 0 := by unfold d;ring
  norm_num only [Nat.cast_ofNat]
  rw [hz,Real.exp_zero,mul_one]
  have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 804)
    (hr.num (show (804:ℝ) ≤ 10^80 by norm_num)) 402
  rw [b.pow] at hm
  exact hm.trans (b.le (by decide))

lemma bend_le (a g : ℝ) : |bend a g| ≤ (1+|a|)*(1+‖g‖) := by
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul,abs_of_pos sC_pos,
    Real.norm_eq_abs]
  have hh := mul_le_of_le_one_left (abs_nonneg g) (by nlinarith [sC_sq,sC_pos] : sC ≤ 1)
  nlinarith [abs_nonneg a,mul_nonneg (abs_nonneg a) (abs_nonneg g)]

lemma crop_point (R : Ruler b) (a g : ℝ) :
    |R.lock (bend a g)*(bend a g)^2 - (bend a g)^2| ≤
      ((R.M^400)⁻¹ * (1+|a|)^402) * gauLarge g := by
  have hp := R.Mp
  have hn := mul_nonneg (by positivity : 0 ≤ (R.M^400)⁻¹ * (1+|a|)^402) (gauLarge_nn g)
  by_cases he : bend a g = 0
  · rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,abs_zero]
    exact hn
  rw [Ruler.lock]
  split
  · rw [one_mul,sub_self,abs_zero]
    exact hn
  next hm =>
    have hl := (not_le.mp (fun ht => hm ⟨he,ht⟩)).le
    rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _),mul_assoc,
      le_inv_mul_iff₀ (by positivity : 0 < R.M^400)]
    have hh := bend_le a g
    have ht := mul_le_mul (pow_le_pow_left₀ hp.le (hl.trans hh) 400)
      (pow_le_pow_left₀ (abs_nonneg _) hh 2) (by positivity) (by positivity)
    rw [sq_abs,← pow_add,mul_pow] at ht
    exact ht

lemma crop_loss (h : Stocks b) (R : Ruler b) (a : ℝ) :
    |R.cropped a-shiftW a| ≤ ((R.M^400)⁻¹ * (1+|a|)^402) * b.w 1 := by
  rw [cropped,shiftW,← (bend_square a).2,
    ← integral_sub (R.lock_int a) (bend_square a).1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (gauLarge_int.const_mul ((R.M^400)⁻¹ * (1+|a|)^402))
    (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact crop_point R a g
  rw [integral_const_mul]
  have := R.Mp
  exact mul_le_mul_of_nonneg_left h.gauFee (by positivity)

lemma crop_price (h : Stocks b) (R : Ruler b) (a : ℝ) :
    |Real.exp (-(a^2/2)) * R.cropped a - W a| ≤ b.w (-79000) := by
  change |Real.exp (-(a^2/2)) * R.cropped a - Real.exp (-(a^2/2))*shiftW a| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (crop_loss h R a) (Real.exp_pos _).le).trans
  rw [← mul_assoc, mul_left_comm (Real.exp _), R.bound, b.pow,b.inv]
  exact b.mul_le (b.mul_le le_rfl (exp_weight R.rich a) (by positivity)
    (k := -79598) (by decide)) le_rfl (b.nn _) (by decide)

lemma bill_main (h : Stocks b) (hg : Good R) (a : ℝ) :
    |billAt (RL.pred R) a - (-RL.fee R)*W a| ≤ b.w (-235197) := by
  have hh : |ridgeCost R a - (-RL.fee R)*W a| ≤ b.w (-257998) := by
    rw [ridge_eq,← mul_sub,abs_mul,abs_neg,abs_of_pos hg.fee_pos]
    exact b.mul_le hg.fee_upper (crop_price h R a) (abs_nonneg _) (by decide)
  exact (abs_sub_le ..).trans (b.add_le (ridge_price R _) hh (by decide) (by decide))

lemma bill_mean (h : Stocks b) (hg : Good R) (S : Many.Spec K) (j : ℝ) :
    |(∫ x, billAt (RL.pred R) (S.bias b j x) ∂law K) -
      (-RL.fee R)*(∫ x, W (S.bias b j x) ∂law K)| ≤ b.w (-235197) := by
  have hc := S.bias_ct b j
  have hi := (pred_test R).bill_int (law K) hc.measurable
  have hj : Integrable (fun x => (-RL.fee R)*W (S.bias b j x)) (law K) :=
    cube_int (by unfold W;fun_prop)
  rw [← integral_const_mul,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := law K) (b.w (-235197)))
    (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact bill_main h hg _
  rw [integral_const,probReal_univ,one_smul]

end Twist.RL.LocalPrice
end
