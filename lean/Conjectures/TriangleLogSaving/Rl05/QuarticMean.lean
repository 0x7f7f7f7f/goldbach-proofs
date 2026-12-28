import Conjectures.TriangleLogSaving.Rl05.Core
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory Metric MeromorphicOn
open scoped Classical

private lemma mean_log {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|))
    (hne : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 1 := by
  rw [hf.circleAverage_log_norm hne]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall (0:ℂ) |(1:ℝ)|
  · refine mul_nonneg (mod_cast hf.divisor_nonneg z) ?_
    rw [zero_sub, norm_neg, one_mul]
    by_cases h : z = 0
    · simp [h]
    apply Real.log_nonneg
    exact one_le_inv₀ (norm_pos_iff.mpr h) |>.mpr (by simpa using mem_closedBall_zero_iff.mp hz)
  simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

private lemma quartic_log {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.log (Real.exp 4 / a * x) ≤ (4 / quartic a) * quartic x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,quartic]
  have he := Real.log_le_sub_one_of_pos (div_pos
    (show 0 < quartic x by unfold quartic; positivity)
    (show 0 < quartic a by unfold quartic; positivity))
  rw [Real.log_div (by unfold quartic; positivity) (by unfold quartic; positivity)] at he
  have hlog {y : ℝ} (hy : 0 < y) : Real.log (quartic y) = Real.log y / 2 / 2 := by
    rw [quartic,Real.log_sqrt (by positivity),Real.log_sqrt hy.le]
  rw [hlog h,hlog ha] at he
  rw [Real.log_mul (by positivity) h.ne',Real.log_div (Real.exp_pos _).ne' ha.ne',
    Real.log_exp,div_mul_eq_mul_div, mul_div_assoc]
  linarith

private lemma mean_real (f : ℂ → ℝ) :
    (∫ t, f (turn t) ∂unitLaw) = Real.circleAverage f 0 1 := by
  rw [Real.circleAverage_def,unitLaw,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have he (t : ℝ) : turn t = circleMap 0 1 (2*Real.pi*t) := by simp [turn,circleMap]
  simp_rw [he]
  simpa only [mul_zero,mul_one] using intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun t => f (circleMap 0 1 t)) Real.two_pi_pos.ne'

/-- Jensen with a scale chosen so that zero values also satisfy the logarithmic bound. -/
lemma quartic_mean {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|)) :
    quartic ‖f 0‖ ≤ ∫ t, quartic ‖f (turn t)‖ ∂unitLaw := by
  by_cases he : f 0 = 0
  · rw [he,norm_zero,quartic,Real.sqrt_zero,Real.sqrt_zero]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  let a := ‖f 0‖
  have ha : 0 < a := norm_pos_iff.mpr he
  let F := fun z => ((Real.exp 4 / a : ℝ) : ℂ) * f z
  have hF : AnalyticOnNhd ℂ F (closedBall 0 |(1:ℝ)|) :=
    fun z hz => analyticAt_const.mul (hf z hz)
  have hn (z : ℂ) : ‖F z‖ = Real.exp 4 / a * ‖f z‖ := by
    rw [show F z = ((Real.exp 4 / a : ℝ) : ℂ) * f z from rfl,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h0 : ‖F 0‖ = Real.exp 4 := (hn 0).trans (div_mul_cancel₀ _ ha.ne')
  have hj := mean_log hF (norm_pos_iff.mp ((Real.exp_pos _).trans_eq h0.symm))
  rw [h0, Real.log_exp] at hj
  let g := fun z => quartic ‖f z‖
  have hc : ContinuousOn g (sphere 0 |(1:ℝ)|) :=
    (hf.continuousOn.mono sphere_subset_closedBall).norm.sqrt.sqrt
  have hi : CircleIntegrable (fun z => Real.log ‖F z‖) 0 1 :=
    (hF.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hgc : CircleIntegrable (fun z => (4 / quartic a : ℝ) • g z) 0 1 :=
    (hc.const_smul (4 / quartic a : ℝ)).circleIntegrable'
  have ht := hj.trans (Real.circleAverage_mono hi hgc (fun z _ => by
      rw [hn,smul_eq_mul]
      exact quartic_log ha (norm_nonneg _)))
  rw [Real.circleAverage_fun_smul,smul_eq_mul,div_mul_eq_mul_div] at ht
  have hp : 0 < quartic a := by unfold quartic; positivity
  change quartic a ≤ ∫ t, g (turn t) ∂unitLaw
  rw [mean_real]
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).mp
    ((le_div_iff₀ hp).mp ht)

lemma visit_quartic (K : ℕ) (u : ℕ → ℂ) (r : ℕ) (s : ℝ) :
    quartic ‖prefix2 K u r‖ ≤ ∫ t, quartic ‖visit K u r s t‖ ∂unitLaw := by
  let f := fun z => quotient K u r (orb s*z)
  have hf : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) := by
    intro z hz
    have h1 : ‖z‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp hz
    have h2 : ‖orb s‖ ≤ 3/4 := by simpa [turn] using orb_cap s 0
    have hh : ‖orb s*z‖ ≤ 3/4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans h2
    exact AnalyticAt.div (f := fun z => prefix3 K u r (orb s*z))
      (g := fun z => polyG K (orb s*z)) (by unfold prefix3; fun_prop)
      (by unfold polyG; fun_prop) (geo_ne K hh)
  have hv := quartic_mean hf
  rw [show f 0 = prefix2 K u r by simp [f,quotient,prefix_zero,geo_zero]] at hv
  exact hv

end Twist.RL
end
