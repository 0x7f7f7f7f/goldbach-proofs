import Conjectures.TriangleLogSaving.Rv01.Layers

noncomputable section
namespace TriangleRv01.Circle
open Osc Complex MeasureTheory Finset

def sample (u : ℂ) (t : ℝ) : ℝ := (u * turn t).re

lemma sample_ct (u : ℂ) : Continuous (sample u) := by
  unfold sample turn
  fun_prop

lemma sample_flip (u : ℂ) : Anti (sample u) := by
  intro t
  simp only [sample,turn_half,mul_neg,neg_re]

lemma sample_bound (u : ℂ) (t : ℝ) : |sample u t| ≤ ‖u‖ := by
  simpa only [sample,norm_mul,turn_one,mul_one] using abs_re_le_norm (u * turn t)

private lemma base_estimate {u : ℂ} (hu : ‖u‖ ≤ 1/1000) :
    ‖∫ t, cis (sample u t) ∂unitLaw‖ ≤ 1 - ‖u‖^2/8 := by
  have ha : Anti (fun t => (sample u t : ℂ)) := by
    intro t
    simp only [sample_flip u t,ofReal_neg]
  have h := avg_one (sample_ct u) ha (sample_bound u)
  have hi : (∫ t, sample u t ^ 2 / 2 ∂unitLaw) = ‖u‖^2 / 4 := unit_power u
  rw [integral_complex_ofReal,hi] at h
  have hn : 0 ≤ 1 - ‖u‖^2/4 := by nlinarith [norm_nonneg u]
  refine (norm_le_norm_sub_add _ (1 - ((‖u‖^2/4 : ℝ) : ℂ))).trans ?_
  rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  rw [ofReal_sub,ofReal_one]
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖u‖)]

private lemma variation (x : ℝ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖exp (((x:ℂ)+y)*I) - (cis x + y*I)‖ ≤ ‖y‖^2 + |x| *‖y‖ := by
  have hv : ‖y * I‖ = ‖y‖ := by simp
  rw [add_mul,exp_add,← show cis x = exp ((x:ℂ)*I) from rfl,
    show cis x * exp (y * I) - (cis x + y * I) =
      cis x*(exp (y*I) - 1 - y*I) + (cis x - 1)*(y*I) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,cis_norm,one_mul,norm_mul]
  exact add_le_add (by simpa only [hv] using norm_exp_sub_one_sub_id_le (hv.le.trans hy))
    (mul_le_mul (cis_one x) hv.le (norm_nonneg _) (abs_nonneg _))

variable {u : ℂ} {v : ℝ → ℂ} {d : ℝ}

lemma axis_crude (u : ℂ) (hc : Continuous v) (ha : Anti v) (hb : ∀ t, ‖v t‖ ≤ d) :
    ‖∫ t, exp (((sample u t:ℂ)+v t)*I) ∂unitLaw‖ ≤ Real.exp (d^2/2) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs : ∀ t, (v (t+1/2)).im = -(v t).im := by
    intro t
    rw [ha t,neg_im]
  have hh := axis_exp (continuous_im.comp hc) hs
    (fun t => (abs_im_le_norm _).trans (hb t)) (-1)
  simpa only [norm_exp,mul_I_re,add_im,ofReal_im,zero_add,Function.comp_apply,
    neg_one_mul,neg_sq,one_pow,one_mul] using hh

lemma axis_fine (hu : ‖u‖ ≤ 1/1000)
    (hc : Continuous v) (ha : Anti v) (hb : ∀ t, ‖v t‖ ≤ d) :
    ‖∫ t, exp (((sample u t:ℂ)+v t)*I) ∂unitLaw‖ ≤ Real.exp (6*d^2 - ‖u‖^2/16) := by
  by_cases hd : d ≤ 1
  · have hx := sample_ct u
    have ht : Continuous (fun t => cis (sample u t)) := cis_cont.comp hx
    have hs : Anti (fun t => v t*I) := by
      intro t
      simp only [ha t,neg_mul]
    have h₁ : Continuous (fun t => exp (((sample u t:ℂ)+v t)*I)) := by fun_prop
    have h₂ : Continuous (fun t => cis (sample u t) + v t*I) := ht.add (hc.mul continuous_const)
    have h := avg_diff h₁ h₂ (D:=d^2+‖u‖*d) (fun t =>
      (variation _ ((hb t).trans hd)).trans
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
          (mul_le_mul (sample_bound u t) (hb t) (norm_nonneg _) (norm_nonneg _))))
    rw [integral_add (unit_int ht) (unit_int (show Continuous (fun t => v t*I) by fun_prop)),hs.zero,add_zero] at h
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h (base_estimate hu)).trans ?_)
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (‖u‖ - 8*d)]
  refine (axis_crude u hc ha hb).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [norm_nonneg u]

lemma fixed_bound (u : ℂ) {v : ℂ} (hb : ‖v‖ ≤ d) :
    ‖exp (((sample u 0:ℂ)+v)*I)‖ ≤ Real.exp (1+d^2) := by
  rw [norm_exp,mul_I_re,add_im,ofReal_im,zero_add]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans <| (abs_im_le_norm v).trans <|
    hb.trans (by nlinarith [sq_nonneg (d-1)]))

end TriangleRv01.Circle
end
