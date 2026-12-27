import Conjectures.TriangleLogSaving.Ig04.ShiftInverse

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581
open scoped Topology ComplexConjugate

variable {T a b c x : ℝ} {r s z : ℂ}

lemma line_cont (b : ℝ) : Continuous (verticalPoint b) := by
  unfold verticalPoint
  fun_prop

lemma ne_of_re (h : 0 < s.re) : s ≠ 0 := by
  intro e
  simp [e] at h

lemma edge_le (h : b ≤ s.re) (hb : 0 < b) (x : ℝ) :
    ‖edge x s‖ ≤ Real.exp (s.re * x) / b := by
  rw [edge, norm_div, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hb
    (h.trans ((le_abs_self _).trans (abs_re_le_norm _)))

lemma edge_line (hb : 0 < b) (x t : ℝ) :
    ‖edge x (verticalPoint b t)‖ ≤ Real.exp (b * x) / b := by
  simpa only [verticalPoint_re] using edge_le (verticalPoint_re b t).ge hb x

lemma edge_cont (hb : 0 < b) (x : ℝ) :
    Continuous (fun t => edge x (verticalPoint b t)) := by
  exact ((line_cont b).mul continuous_const).cexp.div (line_cont b)
    (fun t => ne_of_re (by simpa using hb : 0 < (verticalPoint b t).re))

lemma edge_int {F : ℝ → ℂ} (hb : 0 < b) (x : ℝ)
    (hF : Integrable F) (hFc : Continuous F) :
    Integrable (fun t => F t * edge x (verticalPoint b t)) := by
  refine (hF.norm.mul_const (Real.exp (b*x) / b)).mono'
    (hFc.mul (edge_cont hb x)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (edge_line hb x t) (norm_nonneg _)

lemma slope_cont (T b : ℝ) :
    Continuous (fun t => deriv (seedM T) (verticalPoint b t)) :=
  (seed_diff T).deriv.continuous.comp (line_cont b)

lemma slope_int (hT : 0 ≤ T) (hb : 0 < b) :
    Integrable (fun t => deriv (seedM T) (verticalPoint b t)) := by
  have hw : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2:ℝ))) :=
    integrable_one_add_norm (by simp)
  refine (hw.const_mul (4 * amp T)).mono' (slope_cont T b).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, Real.norm_eq_abs]
  simpa only [verticalPoint_im] using
    seed_slope hT (s := verticalPoint b t) (by simpa using hb.le)

def J (T : ℝ) (r : ℂ) (s : ℂ) : ℂ :=
  -deriv (seedM T) s / (1 - r * seedM T s)

def integralJ (T b x : ℝ) (r : ℂ) : ℂ :=
  rate * ∫ t, J T r (verticalPoint b t) * edge x (verticalPoint b t)

def Safe (T b : ℝ) (r : ℂ) : Prop := ∀ t, 1 - r * seedM T (verticalPoint b t) ≠ 0

lemma safe_right (hp : Spectrum T a c z) (hr : ‖r‖ = 1) : Safe T a r := by
  intro t
  have hlt : ‖r * seedM T (verticalPoint a t)‖ < 1 := by
    rw [norm_mul, hr, one_mul]
    exact (seed_vert T a t).trans_lt hp.small
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl _ hlt

lemma safe_left (hp : Spectrum T a c z) : Safe T c (-1) := by
  have hz : c < z.re := by linarith only [hp.hg,hp.ha]
  intro t
  rw [neg_one_mul, sub_neg_eq_add]
  intro he
  rcases (hp.pair _ (verticalPoint_re c t).ge).mp he with h|h
  · exact hz.ne ((verticalPoint_re c t).symm.trans (congrArg Complex.re h))
  · exact hz.ne ((verticalPoint_re c t).symm.trans ((congrArg Complex.re h).trans (conj_re z)))

lemma inv_large (hT : 0 ≤ T) (hr : ‖r‖ = 1) (hs : 0 ≤ s.re)
    (ht : 2 * amp T ≤ |s.im|) : ‖(1 - r * seedM T s)⁻¹‖ ≤ 2 := by
  have h1 : ‖r * seedM T s‖ ≤ 1/2 := by
    rw [norm_mul, hr, one_mul]
    refine (seed_decay hT hs).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg s.im, sq_nonneg |s.im|]
  have h2 := norm_sub_norm_le (1 : ℂ) (r * seedM T s)
  rw [norm_one] at h2
  have h3 : 1/2 ≤ ‖1 - r * seedM T s‖ := by linarith
  rw [norm_inv]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) h3).trans_eq
    (by norm_num)

lemma J_cont (hs : Safe T b r) :
    Continuous (fun t => J T r (verticalPoint b t)) := by
  exact (slope_cont T b).neg.div
    (continuous_const.sub (continuous_const.mul ((seed_diff T).continuous.comp (line_cont b)))) hs

lemma J_int (hT : 0 ≤ T) (hr : ‖r‖ = 1) (hb : 0 < b) (hs : Safe T b r) :
    Integrable (fun t => J T r (verticalPoint b t)) := by
  have hi : Continuous (fun t => (1 - r * seedM T (verticalPoint b t))⁻¹) :=
    (continuous_const.sub (continuous_const.mul ((seed_diff T).continuous.comp
      (line_cont b)))).inv₀ hs
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(2 * amp T)) (b := 2 * amp T)).exists_bound_of_continuousOn
    hi.continuousOn
  refine ((slope_int hT hb).norm.mul_const (max 2 D)).mono' (J_cont hs).aestronglyMeasurable ?_
  filter_upwards with t
  rw [J, div_eq_mul_inv, norm_mul, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total (2 * amp T) |t| with ht | ht
  · exact (inv_large hT hr (by simpa using hb.le : 0 ≤ (verticalPoint b t).re)
      (by simpa using ht)).trans (le_max_left _ _)
  · exact (hD t (abs_le.mp ht)).trans (le_max_right _ _)

lemma integralJ_bound (hT : 0 ≤ T) (hr : ‖r‖ = 1) (hb : 0 < b) (hs : Safe T b r) :
    ∃ C : ℝ, ∀ x : ℝ, ‖integralJ T b x r‖ ≤ C * Real.exp (b*x) := by
  let f (t : ℝ) := J T r (verticalPoint b t)
  have hi : Integrable f := J_int hT hr hb hs
  refine ⟨‖rate‖ * (∫ t, ‖f t‖) / b, fun x => ?_⟩
  rw [integralJ, norm_mul]
  calc
    _ ≤ ‖rate‖ * (∫ t, ‖f t‖ * (Real.exp (b*x) / b)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (edge_line hb x t) (norm_nonneg _))
    _ = _ := by rw [integral_mul_const]; ring

end Ig04Core.Mell
