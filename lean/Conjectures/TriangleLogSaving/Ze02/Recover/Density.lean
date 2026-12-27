import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform Topology
namespace GridStability.Recover

/- The factor two from the logarithmic change of variables is kept
   in the integral. It cancels the dilation in the Fourier transform. -/
def density (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun u => f (Real.log u / 2) / (u : ℂ))

theorem density_neg (f : ℝ → ℂ) {u : ℝ} (hu : u < 0) : density f u = 0 :=
  indicator_of_notMem (not_lt.mpr hu.le) _

theorem density_exp (f : ℝ → ℂ) (r : ℝ) :
    density f (Real.exp (2*r)) = f r / (Real.exp (2*r) : ℂ) := by
  rw [density, indicator_of_mem (mem_Ioi.mpr (Real.exp_pos _)), Real.log_exp,
    mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

theorem density_continuousAt {f : ℝ → ℂ} (hf : Continuous f) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (density f) u := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · refine (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hn] with v hv
    exact density_neg f hv
  · have hc : ContinuousAt (fun v : ℝ => f (Real.log v / 2) / (v : ℂ)) u := by
      refine ContinuousAt.div ?_ Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr hu)
      exact hf.continuousAt.comp ((Real.continuousAt_log hu).div_const 2)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hp] with v hv
    exact indicator_of_mem (mem_Ioi.mpr hv) _

private lemma log_pullback (f : ℝ → ℂ) (x : ℝ) :
    Real.exp x • (f (Real.log (Real.exp x) / 2) / (Real.exp x : ℂ)) = f (x / 2) := by
  rw [Real.log_exp, Complex.real_smul, mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

theorem density_integrable {f : ℝ → ℂ} (hf : Integrable f) : Integrable (density f) := by
  rw [density, integrable_indicator_iff measurableSet_Ioi, ← integrable_comp_exp]
  simp_rw [log_pullback]
  exact hf.comp_div two_ne_zero

theorem density_integral (f : ℝ → ℂ) :
    (∫ u : ℝ, density f u) = 2 * ∫ r : ℝ, f r := by
  rw [density, integral_indicator measurableSet_Ioi, ← integral_comp_exp]
  simp_rw [log_pullback]
  rw [Measure.integral_comp_div, abs_of_pos two_pos, Complex.real_smul, Complex.ofReal_ofNat]

theorem density_mul (f g : ℝ → ℂ) :
    (fun u => g u * density f u) = density (fun r => g (Real.exp (2*r)) * f r) := by
  funext u
  by_cases hu : 0 < u
  · simp only [density, indicator_of_mem (mem_Ioi.mpr hu), mul_div_assoc]
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Real.exp_log hu]
  · simp only [density, indicator_of_notMem (mt mem_Ioi.mp hu), mul_zero]

end GridStability.Recover
