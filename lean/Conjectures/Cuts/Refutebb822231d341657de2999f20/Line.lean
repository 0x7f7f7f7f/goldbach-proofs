import Conjectures.TriangleLogSaving.Ze02.Mobius.Result

/- With credit to xiao-qiu-qiu for ZE02, Mobius.Line and Mobius.Transform.
A bound on the value is enough here. No bounds on derivatives are assumed. -/
noncomputable section
open MeasureTheory ZetaWindow GridStability GridStability.Mobius
open scoped ArithmeticFunction.Moebius
namespace OneSide

def dens (w : ℝ → ℝ) (r : ℝ) := Real.exp (r/2) * w r

lemma undens {w : ℝ → ℝ} (h : Continuous (dens w)) : Continuous w := by
  have hh : w = fun x => dens w x / Real.exp (x/2) := by
    ext x
    rw [dens, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [hh]
  exact h.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')

variable {f : ℝ → ℝ} {s : ℂ} {B : ℝ}

theorem weight_integrable (hf : Continuous f) (hB : 0 < B) (hb : ∀ x, |f x| ≤ B * Real.exp (-|x|)) (hs : line s) :
    Integrable (weight f s) := by
  apply ((exp_integrable (by norm_num : (-1/4:ℝ) < 0)).const_mul B).mono'
  · exact Continuous.aestronglyMeasurable (by unfold weight; fun_prop)
  refine ae_of_all _ fun r => ?_
  rw [norm_weight f hs]
  refine (mul_le_mul_of_nonneg_left (hb r) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  exact Real.exp_monotone (by linarith [le_abs_self r])

/- Reserve one eighth of exponential decay on both ends of the line.
   The translation then costs at most one eighth of the Dirichlet exponent. -/
theorem tilted_bound (hB : 0 < B) (hb : ∀ x, |f x| ≤ B * Real.exp (-|x|)) (r : ℝ) :
    |W f r| ≤ cost (9/8) * (B * Real.exp (-(3/4*r) - 1/8*|r|)) := by
  refine abs_sum_bound (by norm_num : (1:ℝ) < 9/8) ?_
  intro d
  rw [Real.norm_eq_abs, piece, abs_mul]
  refine (mul_le_mul (coeff_bound d) (hb _) (abs_nonneg _) (damp_nonneg _ _)).trans ?_
  by_cases hd : d = 0
  · subst d
    rw [damp_zero (by norm_num : (0:ℝ) < 1/2), zero_mul]
    exact mul_nonneg (damp_nonneg _ _) (by positivity)
  rw [mul_left_comm, mul_left_comm (damp (9/8) d), damp_pos_eq _ hd, damp_pos_eq _ hd, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have ht : |r| ≤ |r + Real.log d| + Real.log d := by
    have h := abs_sub (r + Real.log d) (Real.log d)
    rwa [add_sub_cancel_right, abs_of_nonneg (Real.log_natCast_nonneg d)] at h
  apply Real.exp_monotone
  linarith [le_abs_self (r + Real.log d), abs_nonneg (r + Real.log d)]

theorem series_weight_integrable (hc : Continuous (W f)) (hB : 0 < B) (hb : ∀ x, |f x| ≤ B * Real.exp (-|x|)) (hs : line s) :
    Integrable (weight (W f) s) := by
  apply ((exp_integrable (by norm_num : (-1/8:ℝ) < 0)).const_mul (cost (9/8) * B)).mono'
  · exact Continuous.aestronglyMeasurable (by unfold weight; fun_prop)
  refine ae_of_all _ fun r => ?_
  rw [norm_weight _ hs]
  refine (mul_le_mul_of_nonneg_left (tilted_bound hB hb r) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc (cost (9/8)), mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem series_transform (hf : Continuous f) (hB : 0 < B) (hb : ∀ x, |f x| ≤ B * Real.exp (-|x|)) (hs : line s) :
    trans f s = riemannZeta s * (∫ r : ℝ, weight (W f) s r) := by
  have hr : 1 < s.re := by rw [show s.re = 5/4 from hs]; norm_num
  have hz := LSeries_one_mul_Lseries_moebius hr
  rw [LSeries_one_eq_riemannZeta hr] at hz
  have hi (d : ℕ) : Integrable (shifted f s d) :=
    ((weight_integrable hf hB hb hs).comp_add_right (Real.log d)).const_mul _
  have he (d : ℕ) : (∫ r : ℝ, shifted f s d r) = dirTerm s d * trans f s := by
    unfold shifted
    rw [integral_const_mul, integral_add_right_eq_self]
    rfl
  rw [weighted_series, ← integral_tsum_of_summable_integral_norm hi (shifted_norm_sum hs f)]
  simp_rw [he]
  rw [tsum_mul_right, ← mul_assoc]
  change trans f s = riemannZeta s * LSeries (fun n => (μ n : ℂ)) s * trans f s
  rw [hz, one_mul]

end OneSide
