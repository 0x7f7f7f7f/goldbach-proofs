import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A compact frequency representation of the truncated logarithm.
    The auxiliary distribution is uniform on the unit circle. -/
noncomputable section
namespace TriangleRv01.LogKernel
open MeasureTheory Filter Set
open scoped Classical

def test (u z : ℂ) := Complex.exp (Complex.I * ((u*z).re:ℂ))
def freq (p : ℝ × ℝ) : ℂ := (Real.exp p.1 : ℂ) *
  Complex.exp (((2*Real.pi*p.2:ℝ):ℂ)*Complex.I)
def ray (s t : ℝ) := Complex.exp
  (Complex.I * ((Real.exp s * Real.cos (2*Real.pi*t) : ℝ) : ℂ))
def circle (s : ℝ) := ∫ t in Icc (0:ℝ) 1, ray s t
abbrev slab (T : ℝ) := ((volume : Measure ℝ).restrict (Icc (-T) T)).prod
  ((volume : Measure ℝ).restrict (Icc 0 1))
def smooth (T : ℝ) (z : ℂ) :=
  ∫ p, test (freq p) 1 - test (freq p) z ∂slab T

lemma norm_test (u z : ℂ) : ‖test u z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma test_zero (z : ℂ) : test 0 z = 1 := by simp [test]
lemma test_bound (u z : ℂ) : ‖test u 1 - test u z‖ ≤ 2 := by
  exact (norm_sub_le ..).trans (by rw [norm_test,norm_test]; norm_num)
lemma norm_freq (p : ℝ × ℝ) : ‖freq p‖ = Real.exp p.1 := by
  simp only [freq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,
    Complex.norm_exp_ofReal_mul_I,mul_one]
lemma mass {T : ℝ} (hT : 0 ≤ T) : (slab T).real Set.univ = 2*T := by
  rw [← Set.univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le zero_le_one]
  ring
lemma freq_bound (T : ℝ) : ∀ᵐ p ∂slab T, ‖freq p‖ ≤ Real.exp T := by
  have h := Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Icc (-T) T))
    (ν:=volume.restrict (Icc (0:ℝ) 1))
  filter_upwards [h.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact (norm_freq p).trans_le (Real.exp_le_exp.mpr hp.2)

lemma smooth_le {T : ℝ} (hT : 0 ≤ T) (z : ℂ) : ‖smooth T z‖ ≤ 4*T := by
  refine (norm_integral_le_of_norm_le_const (μ:=slab T)
    (Eventually.of_forall (fun p => test_bound (freq p) z))).trans ?_
  rw [mass hT]
  linarith

lemma continuous_smooth (T : ℝ) : Continuous (smooth T) := by
  apply continuous_of_dominated (bound:=fun _ => (2:ℝ))
  · intro z
    exact (show Continuous (fun p => test (freq p) 1 - test (freq p) z) by
      unfold test freq;fun_prop).aestronglyMeasurable
  · exact fun z => Eventually.of_forall fun p => test_bound _ _
  · exact integrable_const _
  · exact Eventually.of_forall fun p => by unfold test; fun_prop

lemma continuous_circle : Continuous circle := by
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · exact fun s => (show Continuous (ray s) by unfold ray;fun_prop).aestronglyMeasurable
  · exact fun s => Eventually.of_forall (fun t => (Complex.norm_exp_I_mul_ofReal _).le)
  · exact integrable_const _
  · exact Eventually.of_forall fun t => by unfold ray;fun_prop

lemma test_one (s t : ℝ) : test (freq (s,t)) 1 = ray s t := by
  simp only [test,freq,mul_one,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,ray]

private lemma rotated {z : ℂ} (hz : z ≠ 0) (s t : ℝ) :
    freq (s,t) * z =
      freq (s+Real.log ‖z‖, t+z.arg/(2*Real.pi)) := by
  have he : 2*Real.pi*(t+z.arg/(2*Real.pi)) = 2*Real.pi*t + z.arg := by
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  simp only [freq,Real.exp_add,Real.exp_log (norm_pos_iff.mpr hz),
    he,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  calc
    _ = (Real.exp s : ℂ) * Complex.exp (↑(2*Real.pi*t:ℝ) * Complex.I)
          * (↑‖z‖ * Complex.exp (z.arg*Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I];push_cast;rfl
    _ = _ := by push_cast; ring

private lemma shifted {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    (∫ t in Icc (0:ℝ) 1, test (freq (s,t)) z) = circle (s+Real.log ‖z‖) := by
  let f := ray (s+Real.log ‖z‖)
  have hp : Function.Periodic f 1 := by
    intro t
    simp [f,ray,mul_add]
  have h (t : ℝ) : test (freq (s,t)) z = f (t+z.arg/(2*Real.pi)) := by
    unfold f
    rw [←test_one]
    unfold test
    rw [mul_one,rotated hz]
  simp_rw [h]
  change _ = ∫ t in Icc (0:ℝ) 1, f t
  rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume)),
      ← setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume)),
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
  simpa only [zero_add] using hp.intervalIntegral_add_eq (z.arg/(2*Real.pi)) 0

lemma smooth_circle {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ≠ 0) :
    smooth T z = ∫ s in -T..T, circle s - circle (s+Real.log ‖z‖) := by
  have hi : Integrable (fun p => test (freq p) 1-test (freq p) z) (slab T) :=
    (integrable_const (2:ℝ)).mono' (by
      have hc : Continuous (fun p => test (freq p) 1-test (freq p) z) := by
        unfold test freq;fun_prop
      exact hc.aestronglyMeasurable) (Eventually.of_forall fun p => test_bound _ _)
  rw [smooth,integral_prod _ hi,intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hf (w : ℂ) : Continuous (fun t => test (freq (s,t)) w) := by
    unfold test freq;fun_prop
  dsimp only
  rw [integral_sub (hf 1).integrableOn_Icc (hf z).integrableOn_Icc,shifted hz]
  simp only [test_one,circle]

end TriangleRv01.LogKernel
end
