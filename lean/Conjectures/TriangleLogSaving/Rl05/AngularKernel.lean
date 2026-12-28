import Conjectures.TriangleLogSaving.Rl05.AngularArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Twist.RL
open Real Osc MeasureTheory

def weight (e r t : ℝ) := e^2 / (e^2+(t-r)^2)
variable {e t r u : ℝ} {b : Base}

lemma weight_ct (he : 0 < e) (r : ℝ) : Continuous (weight e r) :=
  continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun t => by change e^2 + (t-r)^2 ≠ 0; positivity)

lemma weight_nn (e r t : ℝ) : 0 ≤ weight e r t := by
  unfold weight
  positivity

lemma weight_core (he : 0 < e) (hd : |t-r| ≤ e) : 1 ≤ 2 * weight e r t := by
  rw [weight,← mul_div_assoc,one_le_div (by positivity)]
  have h := pow_le_pow_left₀ (abs_nonneg (t-r)) hd 2
  rw [sq_abs] at h
  linarith

lemma weight_tail (he : 0 < e) (hd : e ≤ |t-r|) :
    e^2 ≤ 2 * weight e r t * |t-r|^2 := by
  rw [weight,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),sq_abs]
  have h := pow_le_pow_left₀ he.le hd 2
  rw [sq_abs] at h
  linear_combination e^2 * h

lemma weight_est (he : 0 < e) (r a u : ℝ) :
    (∫ t in a..u, weight e r t) ≤ 4 * e := by
  let F := fun t => e * arctan ((t-r)/e)
  have hf (t : ℝ) : HasDerivAt F (weight e r t) t := by
    have ht := (((hasDerivAt_id' t).sub_const r).div_const e).arctan.const_mul e
    convert ht using 1
    unfold weight
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    ((weight_ct he r).intervalIntegrable ..)]
  dsimp [F]
  rw [← mul_sub,mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  linarith [arctan_lt_pi_div_two ((u-r)/e), neg_pi_div_two_lt_arctan ((a-r)/e),pi_lt_four]

def penalty (b : Base) (r t : ℝ) :=
  b.w (-23) * weight (b.w (-599990)) r t + 2 * weight (b.w (-610000)) r t

lemma penalty_ct (b : Base) (r : ℝ) : Continuous (penalty b r) :=
  ((weight_ct (b.p (-599990)) r).const_mul (b.w (-23))).add
    ((weight_ct (b.p (-610000)) r).const_mul 2)

lemma penalty_nn (b : Base) (r t : ℝ) : 0 ≤ penalty b r t :=
  (mul_nonneg (b.nn _) (weight_nn ..)).trans
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (weight_nn ..)))

lemma penalty_est (hb : Rich b) (r a u : ℝ) :
    (∫ t in a..u, penalty b r t) ≤ b.w (-600011) := by
  unfold penalty
  rw [intervalIntegral.integral_add (((weight_ct (b.p _) r).const_mul _).intervalIntegrable ..)
      (((weight_ct (b.p _) r).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hw : ∀ i, (∫ t in a..u, weight (b.w i) r t) ≤ b.w (1+i) := fun i =>
    (weight_est (b.p i) r a u).trans (b.mul_le (hb.num (by norm_num)) le_rfl (b.nn _) le_rfl)
  refine b.add_le (i := -600012) (j := -609998) ?_ ?_ (by decide) (by decide)
  · exact (mul_le_mul_of_nonneg_left (hw _) (b.nn _)).trans_eq (b.prod _ _)
  exact (mul_le_mul_of_nonneg_left (hw _) zero_le_two).trans
    (b.mul_le b.w2 le_rfl (b.nn _) (by decide))

lemma penalty_core (hd : |t-r| ≤ b.w (-599990)) : b.w (-24) ≤ penalty b r t := by
  have h := mul_le_mul_of_nonneg_left (weight_core (b.p _) hd) (b.nn (-24))
  rw [mul_one,← mul_assoc] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (b.mul_le le_rfl b.w2 zero_le_two (k := -23) (by decide)) (weight_nn ..)).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_two (weight_nn ..))))

lemma penalty_minor (hd : |t-r| ≤ b.w (-610000)) : 1 ≤ penalty b r t :=
  (weight_core (b.p _) hd).trans
    (le_add_of_nonneg_left (mul_nonneg (b.nn _) (weight_nn ..)))

end Twist.RL
end
