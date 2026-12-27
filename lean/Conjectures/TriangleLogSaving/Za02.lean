import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

section
open MeasureTheory Set
open scoped Real FourierTransform Convolution

noncomputable section

namespace ZA02

def rFourier (f : ℝ → ℝ) (v : ℝ) : ℂ :=
  𝓕 (fun x => (f x : ℂ)) v

lemma rFourier_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    rFourier (fun x => f x + g x) v = rFourier f v + rFourier g v := by
  have hf' : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hg' : Integrable (fun x => (g x : ℂ)) := hg.ofReal
  simp only [rFourier, Real.fourier_eq, Complex.ofReal_add, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff v).mpr hf')
    ((Real.fourierIntegral_convergent_iff v).mpr hg')

lemma rFourier_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    rFourier (fun x => f x - g x) v = rFourier f v - rFourier g v := by
  have hf' : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hg' : Integrable (fun x => (g x : ℂ)) := hg.ofReal
  simp only [rFourier, Real.fourier_eq, Complex.ofReal_sub, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff v).mpr hf')
    ((Real.fourierIntegral_convergent_iff v).mpr hg')

lemma rFourier_const_mul (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    rFourier (fun x => c * f x) v = (c : ℂ) * rFourier f v := by
  simp only [rFourier, Real.fourier_real_eq_integral_exp_smul, Complex.ofReal_mul, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma rFourier_shift (f : ℝ → ℝ) (z v : ℝ) :
    rFourier (fun x => f (x + z)) v =
      Complex.exp (((2 * π * z * v : ℝ) : ℂ) * Complex.I) * rFourier f v := by
  simp only [rFourier, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  let H := fun y : ℝ =>
    Complex.exp (((2 * π * z * v : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((-2 * π * y * v : ℝ) : ℂ) * Complex.I) * f y)
  change _ = ∫ y, H y
  rw [← integral_add_right_eq_self H z]
  apply integral_congr_ae
  filter_upwards with x
  unfold H
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma rFourier_convolution {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    rFourier (f ⋆ g) v = rFourier f v * rFourier g v := by
  have hf' : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hg' : Integrable (fun x => (g x : ℂ)) := hg.ofReal
  unfold rFourier
  rw [← Real.fourier_mul_convolution_eq hf' hg']
  suffices he : (fun x => ((f ⋆ g) x : ℂ)) =
      ((fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (g x : ℂ))) by
    rw [he]
  funext x
  rw [convolution_lsmul, convolution_mul]
  simp only [smul_eq_mul, ← integral_complex_ofReal, Complex.ofReal_mul]

lemma rFourier_continuous {f h : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ v, rFourier f v = (h v : ℂ)) : Continuous h := by
  have hf' : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hc : Continuous (rFourier f) := by
    unfold rFourier
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf')]
    exact BoundedContinuousFunction.continuous _
  have he' : h = fun v => (rFourier f v).re := by
    funext v
    rw [he, Complex.ofReal_re]
  rw [he']
  exact Complex.continuous_re.comp hc

def quarterShift (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * f x - f (x - 1/4) - f (x + 1/4)

lemma quarterShift_integrable {f : ℝ → ℝ} (hf : Integrable f) : Integrable (quarterShift f) :=
  ((hf.const_mul 2).sub (hf.comp_sub_right (1/4))).sub (hf.comp_add_right (1/4))

lemma rFourier_quarterShift {f : ℝ → ℝ} (hf : Integrable f) (v : ℝ) :
    rFourier (quarterShift f) v =
      ((2 - 2 * Real.cos (π * v / 2) : ℝ) : ℂ) * rFourier f v := by
  unfold quarterShift
  have hf2 : Integrable (fun x => 2 * f x - f (x - 1/4)) :=
    (hf.const_mul 2).sub (hf.comp_sub_right (1/4))
  rw [rFourier_sub hf2 (hf.comp_add_right (1/4)),
    rFourier_sub (hf.const_mul 2) (hf.comp_sub_right (1/4)), rFourier_const_mul]
  simp only [sub_eq_add_neg, rFourier_shift]
  rw [show 2 * π * -(1 / 4) * v = -(π * v / 2) by ring,
    show 2 * π * (1 / 4) * v = π * v / 2 by ring]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_ofNat, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg]
  ring

end ZA02
end
end

section
open MeasureTheory Set
open scoped Real FourierTransform

noncomputable section

namespace ZA02

def sineKernel (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then -Real.sin (4 * π * |x|) else 0

def sineFourier (v : ℝ) : ℝ :=
  -((1 - Real.cos (π * v)) / (4 * π + 2 * π * v)
    + (1 - Real.cos (π * v)) / (4 * π - 2 * π * v))

lemma sine_kernel_continuous : Continuous sineKernel := by
  unfold sineKernel
  apply continuous_if_le continuous_id.abs continuous_const (by fun_prop) continuousOn_const
  intro x hx
  change |x| = 1 / 2 at hx
  rw [hx, show 4 * π * (1 / 2) = 2 * π by ring, Real.sin_two_pi, neg_zero]

lemma sine_kernel_even (x : ℝ) : sineKernel (-x) = sineKernel x := by
  simp [sineKernel]

lemma sine_kernel_support {x : ℝ} (hx : 1 / 2 < |x|) : sineKernel x = 0 := by
  rw [sineKernel, ite_eq_right (not_le_of_gt hx)]

lemma sine_kernel_compact : HasCompactSupport sineKernel := by
  apply HasCompactSupport.intro (K := Icc (-(1/2) : ℝ) (1/2)) isCompact_Icc
  intro x hx
  exact sine_kernel_support (lt_of_not_ge (fun h => hx (abs_le.mp h)))

lemma sine_kernel_nonpos {x : ℝ} (hx : |x| ≤ 1 / 4) : sineKernel x ≤ 0 := by
  rw [sineKernel, ite_eq_left (show |x| ≤ 1 / 2 by linarith)]
  apply neg_nonpos.mpr
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])

lemma sine_kernel_nonneg {x : ℝ} (hx : 1 / 4 ≤ |x|) : 0 ≤ sineKernel x := by
  unfold sineKernel
  split_ifs with h
  · apply neg_nonneg.mpr
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
      (by nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  · exact le_rfl

lemma sine_kernel_strict : 0 < sineKernel (3 / 8) := by
  rw [sineKernel, abs_of_pos (by norm_num : (0 : ℝ) < 3/8), ite_eq_left (by norm_num)]
  apply neg_pos.mpr
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

private lemma integral_sine (a : ℝ) :
    (∫ x in (0 : ℝ)..(1/2), Real.sin (a*x)) = (1 - Real.cos (a*(1/2))) / a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [intervalIntegral.integral_comp_mul_left Real.sin ha, integral_sin]
  simp only [mul_zero, Real.cos_zero, smul_eq_mul]
  ring

private def integrand (v x : ℝ) : ℂ :=
  Complex.exp (((-2 * π * x * v : ℝ) : ℂ) * Complex.I) • (sineKernel x : ℂ)

private lemma continuous_integrand (v : ℝ) : Continuous (integrand v) := by
  have := sine_kernel_continuous
  unfold integrand
  fun_prop

private lemma integrand_pair (v x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    integrand v (-x) + integrand v x =
      ((-(Real.sin ((4 * π + 2 * π * v) * x)
        + Real.sin ((4 * π - 2 * π * v) * x)) : ℝ) : ℂ) := by
  simp only [integrand, sineKernel, abs_neg, abs_of_nonneg hx.1, ite_eq_left hx.2, smul_eq_mul]
  rw [show -2 * π * -x * v = 2 * π * v * x by ring,
      show -2 * π * x * v = -(2 * π * v * x) by ring,
      show (4 * π + 2 * π * v) * x = 4 * π * x + 2 * π * v * x by ring,
      show (4 * π - 2 * π * v) * x = 4 * π * x - 2 * π * v * x by ring,
      Real.sin_add, Real.sin_sub]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg]
  ring

lemma sine_kernel_fourier (v : ℝ) :
    𝓕 (fun x => (sineKernel x : ℂ)) v = (sineFourier v : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, integrand v x) = _
  have hs : ∀ x : ℝ, x ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → integrand v x = 0 := by
    intro x hx
    simp [integrand, sine_kernel_support (lt_of_not_ge (fun h => hx (abs_le.mp h)))]
  have hi := (continuous_integrand v).intervalIntegrable (μ := volume)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals (hi _ (0 : ℝ)) (hi _ _)]
  have hneg : (∫ x in (-(1/2) : ℝ)..0, integrand v x) =
      (∫ x in (0 : ℝ)..(1/2), integrand v (-x)) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hcn : Continuous (fun x => integrand v (-x)) := (continuous_integrand v).comp continuous_id.neg
  rw [hneg, ← intervalIntegral.integral_add (hcn.intervalIntegrable _ _) (hi _ _)]
  calc
    _ = ∫ x in (0 : ℝ)..(1/2), ((-(Real.sin ((4 * π + 2 * π * v) * x)
        + Real.sin ((4 * π - 2 * π * v) * x)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact integrand_pair v x hx
    _ = _ := by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_neg,
          intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ => Real.sin ((4 * π + 2 * π * v) * x)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x : ℝ => Real.sin ((4 * π - 2 * π * v) * x)).intervalIntegrable _ _),
          integral_sine, integral_sine,
          show (4 * π + 2 * π * v) * (1/2) = π * v + 2 * π by ring,
          show (4 * π - 2 * π * v) * (1/2) = 2 * π - π * v by ring,
          Real.cos_add_two_pi, Real.cos_two_pi_sub]
      rfl

lemma sine_fourier_zero : sineFourier 0 = 0 := by
  simp [sineFourier]

lemma sine_fourier_nonneg {v : ℝ} (hv : 2 < |v|) : 0 ≤ sineFourier v := by
  have hv' : 4 < v ^ 2 := by nlinarith [sq_abs v]
  have ha : 4 * π + 2 * π * v ≠ 0 := by
    rw [show 4 * π + 2 * π * v = 2 * π * (2 + v) by ring]
    exact mul_ne_zero (by positivity) (by intro h; nlinarith)
  have hb : 4 * π - 2 * π * v ≠ 0 := by
    rw [show 4 * π - 2 * π * v = 2 * π * (2 - v) by ring]
    exact mul_ne_zero (by positivity) (by intro h; nlinarith)
  have hd : 0 < (2 * π * v)^2 - (4 * π)^2 := by
    nlinarith [mul_lt_mul_of_pos_left hv' (show 0 < π ^ 2 by positivity)]
  have he : sineFourier v = (1 - Real.cos (π * v)) * (8 * π) /
      ((2 * π * v)^2 - (4 * π)^2) := by
    unfold sineFourier
    rw [div_add_div _ _ ha hb, ← neg_div, div_eq_div_iff (mul_ne_zero ha hb) hd.ne']
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)) hd.le

end ZA02
end
end

section
open MeasureTheory Set
open scoped Real FourierTransform Convolution

noncomputable section

namespace ZA02

def smoothSine (q : ℝ → ℝ) (c x : ℝ) : ℝ :=
  (sineKernel ⋆ q) x + c * quarterShift q x

def smoothSineFourier (h : ℝ → ℝ) (c v : ℝ) : ℝ :=
  (sineFourier v + c * (2 - 2 * Real.cos (π * v / 2))) * h v

private lemma small_support_compact {q : ℝ → ℝ}
    (hs : ∀ x, 1 / 16 < |x| → q x = 0) : HasCompactSupport q := by
  apply HasCompactSupport.intro (K := Icc (-(1 / 16) : ℝ) (1/16)) isCompact_Icc
  intro x hx
  exact hs x (lt_of_not_ge (fun h => hx (abs_le.mp h)))

private lemma sine_kernel_integrable : Integrable sineKernel :=
  sine_kernel_continuous.integrable_of_hasCompactSupport sine_kernel_compact

lemma smooth_sine_contDiff {q : ℝ → ℝ} (hq : ∀ l : ℕ, ContDiff ℝ l q)
    (hs : ∀ x, 1 / 16 < |x| → q x = 0) (c : ℝ) (l : ℕ) :
    ContDiff ℝ l (smoothSine q c) := by
  have hconv : ContDiff ℝ l (sineKernel ⋆ q) :=
    (small_support_compact hs).contDiff_convolution_right
      (n := (l : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      sine_kernel_integrable.locallyIntegrable (hq l)
  have h := hq l
  unfold smoothSine quarterShift
  fun_prop

lemma smooth_sine_even {q : ℝ → ℝ} (he : ∀ x, q (-x) = q x) (c x : ℝ) :
    smoothSine q c (-x) = smoothSine q c x := by
  have hconv : (sineKernel ⋆ q) (-x) = (sineKernel ⋆ q) x := by
    change (∫ t : ℝ, sineKernel t * q (-x - t)) = ∫ t : ℝ, sineKernel t * q (x - t)
    rw [← integral_neg_eq_self (fun t : ℝ => sineKernel t * q (-x - t))]
    apply integral_congr_ae
    filter_upwards with t
    rw [sine_kernel_even, show -x - -t = -(x - t) by ring, he]
  unfold smoothSine quarterShift
  rw [hconv, he, show -x - (1/4) = -(x + 1/4) by ring,
    show -x + (1/4) = -(x - 1/4) by ring, he, he]
  ring

private lemma smooth_sine_conv_zero {q : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ q x) (hs : ∀ x, 1 / 16 < |x| → q x = 0) :
    (sineKernel ⋆ q) 0 ≤ 0 := by
  change (∫ t : ℝ, sineKernel t * q (0 - t)) ≤ 0
  apply integral_nonpos
  intro t
  change sineKernel t * q (0 - t) ≤ 0
  rcases le_or_gt |t| (1/4) with ht | ht
  · exact mul_nonpos_of_nonpos_of_nonneg (sine_kernel_nonpos ht) (hn _)
  · rw [hs (0-t) (by rw [zero_sub, abs_neg]; linarith), mul_zero]

private lemma smooth_sine_at_zero {q : ℝ → ℝ} (hp : 0 < q 0)
    (hs : ∀ x, 1 / 16 < |x| → q x = 0) :
    smoothSine q (-(sineKernel ⋆ q) 0 / (2*q 0)) 0 = 0 := by
  unfold smoothSine quarterShift
  rw [hs (0 - 1/4) (by norm_num), hs (0 + 1/4) (by norm_num), sub_zero, sub_zero,
    div_mul_cancel₀ _ (by positivity), add_neg_cancel]

private lemma abs_sub_lower (x y : ℝ) : |x| ≤ |x - y| + |y| := by
  simpa using abs_add_le (x-y) y

private lemma outer_shift_zero {q : ℝ → ℝ} (hs : ∀ x, 1 / 16 < |x| → q x = 0)
    {x : ℝ} (hx : 3 / 8 ≤ |x|) : quarterShift q x = 0 := by
  have h1 := abs_sub_lower x (1/4)
  have h2 := abs_sub_lower x (-(1/4))
  norm_num [sub_neg_eq_add] at h1 h2
  unfold quarterShift
  rw [hs x (by linarith), hs (x-1/4) (by linarith), hs (x+1/4) (by linarith)]
  ring

lemma smooth_sine_support {q : ℝ → ℝ} (hs : ∀ x, 1 / 16 < |x| → q x = 0)
    (c x : ℝ) (hx : 9 / 16 < |x|) : smoothSine q c x = 0 := by
  rw [smoothSine, outer_shift_zero hs (by linarith : 3 / 8 ≤ |x|), mul_zero, add_zero]
  change (∫ t : ℝ, sineKernel t * q (x - t)) = 0
  have h : ∀ t : ℝ, sineKernel t * q (x - t) = 0 := by
    intro t
    rcases le_or_gt |t| (1/2) with ht | ht
    · rw [hs (x-t) (by linarith [abs_sub_lower x t]), mul_zero]
    · rw [sine_kernel_support ht, zero_mul]
  simp_rw [h, integral_zero]

private lemma outer_integrand_nonneg {q : ℝ → ℝ} (hn : ∀ x, 0 ≤ q x)
    (hs : ∀ x, 1 / 16 < |x| → q x = 0) {x : ℝ} (hx : 3 / 8 ≤ |x|) (t : ℝ) :
    0 ≤ sineKernel t * q (x - t) := by
  rcases le_or_gt (1/4) |t| with ht | ht
  · exact mul_nonneg (sine_kernel_nonneg ht) (hn _)
  · rw [hs (x-t) (by linarith [abs_sub_lower x t]), mul_zero]

lemma smooth_sine_nonneg {q : ℝ → ℝ} (hn : ∀ x, 0 ≤ q x)
    (hs : ∀ x, 1 / 16 < |x| → q x = 0) (c x : ℝ) (hx : 3 / 8 ≤ |x|) :
    0 ≤ smoothSine q c x := by
  rw [smoothSine, outer_shift_zero hs hx, mul_zero, add_zero]
  change 0 ≤ ∫ t : ℝ, sineKernel t * q (x - t)
  exact integral_nonneg (outer_integrand_nonneg hn hs hx)

lemma smooth_sine_pos {q : ℝ → ℝ} (hq : Continuous q) (hn : ∀ x, 0 ≤ q x)
    (hp : 0 < q 0) (hs : ∀ x, 1 / 16 < |x| → q x = 0) (c : ℝ) :
    0 < smoothSine q c (3/8) := by
  have hx : (3/8 : ℝ) ≤ |(3/8 : ℝ)| := le_abs_self _
  rw [smoothSine, outer_shift_zero hs hx, mul_zero, add_zero]
  change 0 < ∫ t : ℝ, sineKernel t * q (3/8 - t)
  have hc : Continuous fun t : ℝ => sineKernel t * q (3/8 - t) :=
    sine_kernel_continuous.mul (hq.comp (continuous_const.sub continuous_id))
  have hi : Integrable (fun t : ℝ => sineKernel t * q (3/8 - t)) :=
    (small_support_compact hs).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      sine_kernel_integrable.locallyIntegrable hq (3/8)
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (3/8 : ℝ)) hc hi
    (outer_integrand_nonneg hn hs hx)
  rw [sub_self]
  exact (mul_pos sine_kernel_strict hp).ne'

lemma smooth_sine_integrable {q : ℝ → ℝ} (hq : Integrable q) (c : ℝ) :
    Integrable (smoothSine q c) := by
  have hc : Integrable (sineKernel ⋆ q) :=
    sine_kernel_integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hq
  exact hc.add ((quarterShift_integrable hq).const_mul c)

lemma smooth_sine_fourier {q h : ℝ → ℝ} (hq : Integrable q)
    (hF : ∀ v, 𝓕 (fun x => (q x : ℂ)) v = (h v : ℂ)) (c v : ℝ) :
    rFourier (smoothSine q c) v = (smoothSineFourier h c v : ℂ) := by
  have hc : Integrable (sineKernel ⋆ q) :=
    sine_kernel_integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hq
  unfold smoothSine
  rw [rFourier_add hc ((quarterShift_integrable hq).const_mul c),
    rFourier_convolution sine_kernel_integrable hq, rFourier_const_mul,
    rFourier_quarterShift hq]
  unfold rFourier smoothSineFourier
  rw [sine_kernel_fourier, hF]
  push_cast
  ring

lemma smooth_sine_fourier_zero (h : ℝ → ℝ) (c : ℝ) : smoothSineFourier h c 0 = 0 := by
  simp [smoothSineFourier, sine_fourier_zero]

lemma smooth_sine_fourier_nonneg {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v)
    {c : ℝ} (hc : 0 ≤ c) (v : ℝ) (hv : 2 < |v|) : 0 ≤ smoothSineFourier h c v := by
  exact mul_nonneg (add_nonneg (sine_fourier_nonneg hv)
    (mul_nonneg hc (by linarith [Real.cos_le_one (π * v / 2)]))) (hh v)

lemma smooth_sine_fourier_decay {b : ℝ} {h : ℝ → ℝ} {c C a : ℝ}
    (hc : 0 ≤ c) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |h v| ≤ C * Real.exp (-a * |v| ^ b)) :
    ∃ C' a' : ℝ, 0 < C' ∧ 0 < a' ∧
      ∀ v, |smoothSineFourier h c v| ≤ C' * Real.exp (-a' * |v| ^ b) := by
  let A := ∫ t : ℝ, ‖(sineKernel t : ℂ)‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(A + 4*c + 1)*C, a, by positivity, ha, fun v => ?_⟩
  have hS : |sineFourier v| ≤ A := by
    have hS' := Real.norm_fourier_le_integral_norm (fun x => (sineKernel x : ℂ)) v
    rw [sine_kernel_fourier, Complex.norm_real, Real.norm_eq_abs] at hS'
    exact hS'
  have hcos : |2 - 2 * Real.cos (π * v / 2)| ≤ (4 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one (π * v / 2), Real.neg_one_le_cos (π * v / 2)]
  have hm : |sineFourier v + c * (2 - 2 * Real.cos (π * v / 2))| ≤ A + 4*c + 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hc]
    linarith [mul_le_mul_of_nonneg_left hcos hc]
  rw [smoothSineFourier, abs_mul, mul_assoc]
  exact mul_le_mul hm (hbound v) (abs_nonneg _) (by positivity)

theorem kernel_from_bump {b : ℝ} {q h : ℝ → ℝ}
    (hq : ∀ l : ℕ, ContDiff ℝ l q) (he : ∀ x, q (-x) = q x)
    (hn : ∀ x, 0 ≤ q x) (hp : 0 < q 0)
    (hs : ∀ x, 1 / 16 < |x| → q x = 0)
    (hF : ∀ v, 𝓕 (fun x => (q x : ℂ)) v = (h v : ℂ))
    (hh : ∀ v, 0 ≤ h v)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |h v| ≤ C * Real.exp (-a * |v| ^ b)) :
    ∃ g G : ℝ → ℝ,
      (∀ l : ℕ, ContDiff ℝ l g) ∧
      (∀ x, g (-x) = g x) ∧
      g 0 = 0 ∧
      (∀ x, 9 / 16 < |x| → g x = 0) ∧
      (∀ x, 3 / 8 ≤ |x| → 0 ≤ g x) ∧
      0 < g (3/8) ∧
      (∀ v, 𝓕 (fun x => (g x : ℂ)) v = (G v : ℂ)) ∧
      Continuous G ∧
      G 0 = 0 ∧
      (∀ v, 2 < |v| → 0 ≤ G v) ∧
      ∃ C' a' : ℝ, 0 < C' ∧ 0 < a' ∧
        ∀ v, |G v| ≤ C' * Real.exp (-a' * |v| ^ b) := by
  let c := -(sineKernel ⋆ q) 0 / (2 * q 0)
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr (smooth_sine_conv_zero hn hs)) (by positivity)
  have hqc : Continuous q := (hq 0).continuous
  have hqi : Integrable q := hqc.integrable_of_hasCompactSupport (small_support_compact hs)
  exact ⟨smoothSine q c, smoothSineFourier h c, smooth_sine_contDiff hq hs c,
    smooth_sine_even he c, smooth_sine_at_zero hp hs, smooth_sine_support hs c,
    smooth_sine_nonneg hn hs c, smooth_sine_pos hqc hn hp hs c, smooth_sine_fourier hqi hF c,
    rFourier_continuous (smooth_sine_integrable hqi c) (smooth_sine_fourier hqi hF c),
    smooth_sine_fourier_zero h c, smooth_sine_fourier_nonneg hh hc,
    smooth_sine_fourier_decay hc hC ha hbound⟩

end ZA02
end
end

section
open MeasureTheory

noncomputable section

namespace ZA02

lemma exp_double_bound {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, Real.exp (t*x - a*Real.exp (b*x)) ≤ M := by
  let u := t / (a*b)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨Real.exp ((t/b) * (Real.log u - 1)), Real.exp_pos _, fun x => ?_⟩
  have he : (t / b) * Real.exp (b*x - Real.log u) = a * Real.exp (b*x) := by
    rw [Real.exp_sub, Real.exp_log hu]
    unfold u
    field_simp
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*x - Real.log u))
    (show 0 ≤ t / b by positivity)
  rw [he] at h
  apply Real.exp_le_exp.mpr
  have h' : (t/b) * (b*x) = t*x := by field_simp
  linarith

lemma stretched_summable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ => Real.exp (-a * ((n:ℝ)+1) ^ b)) := by
  obtain ⟨M, _, hM⟩ := exp_double_bound ha hb (by norm_num : (0:ℝ) < 2)
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ (hsum.mul_left M)
  intro n
  let y := (n : ℝ) + 1
  have hy : 0 < y := by unfold y; positivity
  have h := hM (Real.log y)
  rw [Real.exp_sub] at h
  rw [show 2 * Real.log y = Real.log y + Real.log y by ring,
    Real.exp_add, Real.exp_log hy, mul_comm b (Real.log y),
    Real.exp_mul (Real.log y) b, Real.exp_log hy] at h
  change Real.exp (-a * y ^ b) ≤ M * (1 / y^2)
  rw [neg_mul, Real.exp_neg, ← mul_div_assoc, mul_one]
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ (Real.exp_pos _)] at h
  nlinarith

private lemma theta_power (b x : ℝ) (n : ℕ) :
    |((n:ℝ)+1) * Real.exp x| ^ b = ((n:ℝ)+1)^b * Real.exp (b*x) := by
  rw [abs_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_comm b x, Real.exp_mul]

lemma theta_summable {b : ℝ} (hb : 0 < b) {G : ℝ → ℝ} {C a : ℝ} (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) (x : ℝ) :
    Summable (fun n : ℕ => G (((n:ℝ)+1)*Real.exp x)) := by
  have he : 0 < a * Real.exp (b * x) := by positivity
  refine Summable.of_norm_bounded ((stretched_summable he hb).mul_left C) ?_
  intro n
  rw [Real.norm_eq_abs]
  apply (hbound _).trans
  rw [theta_power]
  exact le_of_eq (by congr 2; ring)

theorem theta_decay {b : ℝ} (hb : 0 < b) {G : ℝ → ℝ} {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) :
    let F := fun x : ℝ => Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x)
    ∃ C' a' : ℝ, 0 < C' ∧ 0 < a' ∧
      ∀ x : ℝ, 0 ≤ x → F x ≤ C' * Real.exp (-a' * Real.exp (b*x)) := by
  let d := a / 2
  have hd : 0 < d := by unfold d; positivity
  let w := fun n : ℕ => Real.exp (-d * ((n:ℝ)+1)^b)
  have hw : Summable w := stretched_summable hd hb
  have hwpos : 0 < ∑' n, w n := hw.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  obtain ⟨M, hM, hm⟩ := exp_double_bound (show 0 < a / 4 by positivity) hb
    (by norm_num : (0:ℝ) < 1 / 2)
  refine ⟨C * (∑' n, w n) * M, a / 4, by positivity, by positivity, ?_⟩
  intro x hx
  let y := Real.exp (b*x)
  have hy : 1 ≤ y := Real.one_le_exp (by positivity)
  have hterm : ∀ n : ℕ, G (((n:ℝ)+1) * Real.exp x) ≤ C * Real.exp (-d*y) * w n := by
    intro n
    apply (le_abs_self _).trans
    apply (hbound _).trans
    rw [theta_power, mul_assoc, show w n = Real.exp (-d * ((n:ℝ)+1)^b) by rfl, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hn : 1 ≤ ((n:ℝ)+1)^b :=
      Real.one_le_rpow (by simp) hb.le
    change -a * (((n:ℝ)+1)^b * y) ≤ _
    have hny := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hy)
    have hp : y + ((n:ℝ)+1)^b ≤ 2 * (((n:ℝ)+1)^b * y) := by
      nlinarith
    have hpa := mul_le_mul_of_nonneg_left hp ha.le
    unfold d
    linarith
  have hs := (theta_summable hb ha hbound x).tsum_le_tsum hterm (hw.mul_left _)
  rw [hw.tsum_mul_left] at hs
  apply (mul_le_mul_of_nonneg_left hs (Real.exp_pos (x/2)).le).trans
  calc
    _ = C * (∑' n, w n) * Real.exp ((1/2)*x - (a/4)*y) * Real.exp (-(a/4)*y) := by
      unfold d
      rw [mul_assoc (C * _) (Real.exp _) (Real.exp _), ← Real.exp_add]
      rw [show (1/2)*x - (a/4)*y + (-(a/4)*y) = x/2 + -(a/2)*y by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm x) (mul_pos hC hwpos).le) (Real.exp_pos _).le

end ZA02
end
end

section
open MeasureTheory Set
noncomputable section
namespace ZA02

theorem theta_normalize {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hf : ∀ l : ℕ, ContDiff ℝ l F)
    (hn : ∀ x, 0 ≤ F x) (hp : ∃ x, 0 < F x)
    (hs : ∀ x, x < 0 → F x = 0)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hd : ∀ x : ℝ, 0 ≤ x → F x ≤ C * Real.exp (-a * Real.exp (b*x)))
    (hv : ∀ s : ℂ, (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) →
      0 < analyticOrderNatAt riemannZeta s ∧
      ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s →
        (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * F x) = 0) :
    ∃ f : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l f) ∧
      ((∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1) ∧
      (∀ x, x < 0 → f x = 0) ∧
      (∀ s : ℂ, (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) →
        0 < analyticOrderNatAt riemannZeta s ∧
        ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s →
          (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x) = 0) ∧
      ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ x : ℝ, 0 ≤ x → f x ≤ D * Real.exp (-c * Real.exp (b*x)) := by
  have hcont := (hf 0).continuous
  have hbase : IntegrableOn (fun x : ℝ => Real.exp ((-a*b)*x)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hb) 0)
  have hi : IntegrableOn F (Ici 0) := by
    refine Integrable.mono' (hbase.const_mul C) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change ‖F x‖ ≤ C * Real.exp ((-a*b)*x)
    rw [Real.norm_of_nonneg (hn x)]
    refine (hd x hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left (by linarith [Real.add_one_le_exp (b*x)]) (neg_nonpos.mpr ha.le)
  have hi' : Integrable F :=
    hi.integrable_of_forall_notMem_eq_zero (fun x hx => hs x (lt_of_not_ge hx))
  obtain ⟨t, ht⟩ := hp
  let M := ∫ x, F x
  have hM : 0 < M :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hi' hn ht.ne'
  refine ⟨fun x => F x / M, fun l => (hf l).div_const M,
    ⟨fun x => div_nonneg (hn x) hM.le, hi'.div_const M, ?_⟩,
    ?_, ?_, C/M, a, div_pos hC hM, ha, ?_⟩
  · rw [integral_div]
    exact div_self hM.ne'
  · intro x hx
    change F x / M = 0
    rw [hs x hx, zero_div]
  · intro s h
    refine ⟨(hv s h).1, ?_⟩
    intro j hj
    simp only [Complex.ofReal_div, ← mul_div_assoc]
    rw [integral_div, (hv s h).2 j hj, zero_div]
  · intro x hx
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hd x hx) hM.le


end ZA02
end
end

section
open scoped Real
open Filter
namespace ZA02

/-- A whole dyadic block of factors has angles in a fixed subinterval of
(0, π / 2]. This yields stretched-exponential decay, uniformly in every
long enough truncation. The cutoff can depend on the frequency. -/
theorem cos_product_decay {b c : ℝ} (hb : 0 < b) (_hb1 : b < 1) (hc : 0 < c)
    (hc1 : c ≤ 1 / 4) : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ v : ℝ,
      ∀ᶠ n : ℕ in Filter.atTop, |∏ i ∈ Finset.range n,
        Real.cos (2 * π * (c / ((i : ℝ) + 1) ^ (1 / b)) * v)| ≤
          C * Real.exp (-a * |v| ^ b) := by
  let K := 2 * π * c
  let B := (2 : ℝ) ^ (1 / b)
  have hk : 0 < K := by unfold K; positivity
  have hK : K ≤ π / 2 := by
    unfold K
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hc1 Real.pi_pos.le]
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  have hBP : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let α := K / B
  have hα : 0 < α := div_pos hk hBP
  have hαπ : α ≤ π := (div_le_self hk.le hB).trans (by linarith [Real.pi_pos])
  let a := 1 - Real.cos α
  have ha : 0 < a := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ hα
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  refine ⟨Real.exp a, a, Real.exp_pos _, ha, fun v => ?_⟩
  let D := |v| ^ b
  let N := ⌊D⌋₊
  have hD : 0 ≤ D := by unfold D; positivity
  have hN : (N : ℝ) ≤ D := Nat.floor_le hD
  have hN' : D < (N : ℝ) + 1 := Nat.lt_floor_add_one D
  have hpow : D ^ (1 / b) = |v| := by
    unfold D
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hb.ne']
  let arg (i : ℕ) := 2 * π * (c / ((i : ℝ) + 1) ^ (1 / b)) * v
  have block (i : ℕ) (hi : i ∈ Finset.Ico N (N + N)) :
      |Real.cos (arg i)| ≤ Real.exp (-a) := by
    obtain ⟨hil,hiu⟩ := Finset.mem_Ico.mp hi
    have hil' : (N : ℝ) ≤ i := by exact_mod_cast hil
    have hiu' : (i : ℝ) + 1 ≤ (N : ℝ) + N := by exact_mod_cast hiu
    let z := ((i : ℝ) + 1) ^ (1 / b)
    have hz : 0 < z := by unfold z; positivity
    have lo : |v| ≤ z := by
      rw [← hpow]
      exact Real.rpow_le_rpow hD (by linarith) (by positivity)
    have up : z ≤ B * |v| := by
      have aux := Real.rpow_le_rpow (show 0 ≤ (i : ℝ) + 1 by positivity)
        (show (i : ℝ) + 1 ≤ 2 * D by linarith) (show 0 ≤ 1 / b by positivity)
      rw [Real.mul_rpow (by norm_num) hD, hpow] at aux
      exact aux
    have e : |arg i| = K * |v| / z := by
      change |2 * π * (c / z) * v| = _
      rw [abs_mul, abs_of_pos (show 0 < 2 * π * (c / z) by positivity)]
      unfold K
      ring
    have right : |arg i| ≤ π / 2 := by
      rw [e]
      exact le_trans ((div_le_iff₀ hz).mpr (mul_le_mul_of_nonneg_left lo hk.le)) hK
    have left : α ≤ |arg i| := by
      rw [e]
      apply (div_le_div_iff₀ hBP hz).mpr
      calc
        K * z ≤ K * (B * |v|) := mul_le_mul_of_nonneg_left up hk.le
        _ = K * |v| * B := by ring
    have hpos := Real.cos_nonneg_of_mem_Icc (x := |arg i|) ⟨by linarith, right⟩
    rw [← Real.cos_abs, abs_of_nonneg hpos]
    apply (Real.cos_le_cos_of_nonneg_of_le_pi hα.le (by linarith [Real.pi_pos]) left).trans
    have h := Real.add_one_le_exp (-a)
    unfold a at *
    linarith only [h]
  filter_upwards [eventually_ge_atTop (N + N)] with n hn
  have sub : Finset.Ico N (N + N) ⊆ Finset.range n :=
    fun _ h => Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le hn)
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ Finset.Ico N (N + N), |Real.cos (arg i)| :=
      Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => abs_nonneg _)
        (fun _ _ _ => Real.abs_cos_le_one _)
    _ ≤ ∏ _i ∈ Finset.Ico N (N + N), Real.exp (-a) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) block
    _ = Real.exp ((N : ℝ) * -a) := by
      rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, Real.exp_nat_mul]
    _ ≤ Real.exp a * Real.exp (-a * |v| ^ b) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change (N : ℝ) * -a ≤ a + -a * D
      nlinarith only [mul_lt_mul_of_pos_left hN' ha]

end ZA02
end

section
open MeasureTheory Set
open scoped Real FourierTransform Convolution ComplexConjugate

noncomputable section

namespace ZA02

private theorem zs_compact {f : ℝ → ℝ} {r : ℝ}
    (hs : ∀ x, r < |x| → f x = 0) : HasCompactSupport f := by
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Icc (-r) r, isCompact_Icc, fun x hx => hs x ?_⟩
  exact lt_of_not_ge fun h => hx (mem_Icc.mpr (abs_le.mp h))

private theorem zs_conv_support {f g : ℝ → ℝ} {r s : ℝ}
    (hf : ∀ x, r < |x| → f x = 0) (hg : ∀ x, s < |x| → g x = 0)
    (x : ℝ) (hx : r + s < |x|) : (f ⋆ g) x = 0 := by
  have hz (t : ℝ) : f t * g (x-t) = 0 := by
    by_cases ht : r < |t|
    · rw [hf t ht,zero_mul]
    · have ht' := abs_add_le (x-t) t
      rw [sub_add_cancel] at ht'
      rw [hg (x-t) (by linarith),mul_zero]
  simp only [convolution_lsmul,smul_eq_mul,hz,integral_zero]

private theorem zs_conv_nonneg {f g : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) : 0 ≤ (f ⋆ g) x := by
  rw [convolution_lsmul]
  exact integral_nonneg fun t => mul_nonneg (hf t) (hg (x-t))

private theorem zs_conv_pos {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hcs : HasCompactSupport f)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hfp : 0 < f 0) (hgp : 0 < g 0) : 0 < (f ⋆ g) 0 := by
  have hc : Continuous (fun t => f t * g (0-t)) := by fun_prop
  have hk : HasCompactSupport (fun t => f t * g (0-t)) :=
    show HasCompactSupport (f * (fun t => g (0-t))) from hcs.mul_right
  rw [convolution_lsmul]
  simp only [smul_eq_mul]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (hc.integrable_of_hasCompactSupport hk) (fun t => mul_nonneg (hfn t) (hgn (0-t))) ?_
  simpa only [sub_zero] using (mul_pos hfp hgp).ne'

private theorem zs_conv_even {f g : ℝ → ℝ}
    (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x) (x : ℝ) :
    (f ⋆ g) (-x) = (f ⋆ g) x := by
  apply convolution_neg_of_neg_eq
  · exact Filter.Eventually.of_forall hf
  · exact Filter.Eventually.of_forall hg

private theorem zs_conv_smooth {f g : ℝ → ℝ}
    (hf : Integrable f) (hk : HasCompactSupport g) (hg : ∀ l : ℕ, ContDiff ℝ l g)
    (l : ℕ) : ContDiff ℝ l (f ⋆ g) := by
  exact hk.contDiff_convolution_right (n := l) (ContinuousLinearMap.lsmul ℝ ℝ)
    hf.locallyIntegrable (hg l)

private theorem zs_fourier_conj {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (v : ℝ) :
    conj (rFourier f v) = rFourier f v := by
  simp only [rFourier,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_conj,← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,he,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  have heq : -2 * π * -x * v = -(-2 * π * x * v) := by ring
  rw [heq,Complex.ofReal_neg,neg_mul_neg]

private theorem zs_fourier_sq {w : ℝ → ℝ} (hw : Integrable w)
    (he : ∀ x, w (-x) = w x) (v : ℝ) :
    rFourier (w ⋆ w) v = ((‖rFourier w v‖ ^ 2 : ℝ) : ℂ) := by
  rw [rFourier_convolution hw hw]
  have h := Complex.mul_conj (rFourier w v)
  rw [zs_fourier_conj he,Complex.normSq_eq_norm_sq] at h
  exact h

theorem smooth_bump {b : ℝ} {f : ℝ → ℝ}
    (hfc : Continuous f) (hfe : ∀ x, f (-x) = f x) (hfn : ∀ x, 0 ≤ f x)
    (hfp : 0 < f 0) (hfs : ∀ x, 1 / 128 < |x| → f x = 0)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, ‖rFourier f v‖ ≤ C * Real.exp (-a * |v| ^ b)) :
    ∃ q h : ℝ → ℝ,
      (∀ l : ℕ, ContDiff ℝ l q) ∧
      (∀ x, q (-x) = q x) ∧
      (∀ x, 0 ≤ q x) ∧
      0 < q 0 ∧
      (∀ x, 1 / 16 < |x| → q x = 0) ∧
      (∀ v, 𝓕 (fun x => (q x : ℂ)) v = (h v : ℂ)) ∧
      (∀ v, 0 ≤ h v) ∧
      ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
        ∀ v, |h v| ≤ C * Real.exp (-a * |v| ^ b) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1/128,1/64,by norm_num,by norm_num⟩
  have hφp : 0 < φ 0 := φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)
  have hφs (x : ℝ) (hx : 1/64 < |x|) : φ x = 0 := by
    apply φ.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact hx.le
  have hφi : Integrable (fun x => φ x) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hfk := zs_compact hfs
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfk
  let w : ℝ → ℝ := f ⋆ (fun x => φ x)
  have hwd : ∀ l : ℕ, ContDiff ℝ l w :=
    zs_conv_smooth hfi φ.hasCompactSupport (fun _ => φ.contDiff)
  have hwc : Continuous w := (hwd 0).continuous
  have hwe : ∀ x, w (-x) = w x := zs_conv_even hfe φ.neg
  have hwn : ∀ x, 0 ≤ w x := zs_conv_nonneg hfn φ.nonneg'
  have hwp : 0 < w 0 := zs_conv_pos hfc φ.continuous hfk hfn φ.nonneg' hfp hφp
  have hws (x : ℝ) (hx : 1/32 < |x|) : w x = 0 :=
    zs_conv_support hfs hφs x (by linarith)
  have hwk := zs_compact hws
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hwk
  let D : ℝ := 1 + ∫ x : ℝ, ‖(φ x : ℂ)‖
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (integral_nonneg fun _ => norm_nonneg _)
  have hφ (v : ℝ) : ‖rFourier (fun x => φ x) v‖ ≤ D :=
    (Real.norm_fourier_le_integral_norm (fun x => (φ x : ℂ)) v).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨w ⋆ w, fun v => ‖rFourier w v‖^2, zs_conv_smooth hwi hwk hwd,
    zs_conv_even hwe hwe, zs_conv_nonneg hwn hwn,
    zs_conv_pos hwc hwc hwk hwn hwn hwp hwp,
    fun x hx => zs_conv_support hws hws x (by linarith), zs_fourier_sq hwi hwe,
    fun _ => sq_nonneg _, (C*D)^2, 2*a, by positivity, by positivity, ?_⟩
  intro v
  have hv : ‖rFourier w v‖ ≤ C * Real.exp (-a * |v| ^ b) * D := by
    rw [show w = f ⋆ (fun x => φ x) from rfl,rFourier_convolution hfi hφi,norm_mul]
    exact mul_le_mul (hbound v) (hφ v) (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq ?_
  rw [show -(2*a) * |v| ^ b = -a * |v| ^ b + -a * |v| ^ b by ring,Real.exp_add]
  ring

end ZA02
end
end

section
open MeasureTheory Set Filter
open scoped Real FourierTransform Topology
noncomputable section
namespace ZA02.SignMean

/-- The summable shifts fit strictly inside the radius of the tent. -/
theorem widths {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
      Summable (fun i : ℕ => c / ((i : ℝ) + 1) ^ (1 / b)) ∧
      (∑' i : ℕ, c / ((i : ℝ) + 1) ^ (1 / b)) < 1 / 256 := by
  let s := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ (1 / b)
  have hs : Summable s := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (1 / b)).mpr
      ((one_lt_div hb).mpr hb1)
    refine h.congr fun i => ?_
    rw [abs_of_pos (show 0 < (i : ℝ) + 1 by positivity)]
  let M := ∑' n, s n
  have hM : 0 ≤ M := tsum_nonneg fun n => by dsimp [s]; positivity
  let c := (1 / 512) / (M + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have he : c * (M + 1) = 1 / 512 := div_mul_cancel₀ _ (by positivity)
  have hlow := mul_nonneg hc.le hM
  refine ⟨c,hc,by nlinarith,?_⟩
  have hw : (fun i : ℕ => c / ((i : ℝ) + 1) ^ (1 / b)) = fun i => c * s i := by
    funext i
    dsimp [s]
    ring
  rw [hw]
  refine ⟨hs.mul_left c, ?_⟩
  rw [hs.tsum_mul_left]
  change c * M < 1 / 256
  nlinarith

/-- The starting tent and its finite symmetric averages. -/
def curve (d : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => max (1 / 256 - |x|) 0
  | n+1, x => (1 / 2) * (curve d n (x + d n) + curve d n (x + -d n))

variable {d : ℕ → ℝ}

lemma curve_even (d : ℕ → ℝ) (n : ℕ) (x : ℝ) : curve d n (-x) = curve d n x := by
  induction n generalizing x with
  | zero => simp [curve]
  | succ n ih =>
    rw [curve, curve, show -x + d n = -(x + -d n) by ring,
      show -x + -d n = -(x + d n) by ring, ih, ih, add_comm]

lemma curve_range (d : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ curve d n x ∧ curve d n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [curve]
    exact ⟨le_max_right _ _, max_le (by linarith [abs_nonneg x]) zero_le_one⟩
  | succ n ih =>
    rw [curve]
    obtain ⟨hu,hu'⟩ := ih (x + d n)
    obtain ⟨hv,hv'⟩ := ih (x + -d n)
    constructor <;> linarith

lemma curve_lip (d : ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    |curve d n x - curve d n y| ≤ |x - y| := by
  induction n generalizing x y with
  | zero =>
    rw [curve, curve]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 / 256 - |x| - (1 / 256 - |y|) = -(|x| - |y|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x y
  | succ n ih =>
    have h₁ := ih (x + d n) (y + d n)
    have h₂ := ih (x + -d n) (y + -d n)
    rw [add_sub_add_right_eq_sub] at h₁ h₂
    rw [curve, curve]
    obtain ⟨hu,hu'⟩ := abs_le.mp h₁
    obtain ⟨hv,hv'⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma continuous_of_lip {f : ℝ → ℝ} (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    Continuous f := by
  have h : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl x y
  exact h.continuous

lemma curve_dist (hd : ∀ n, 0 ≤ d n) (x : ℝ) (n : ℕ) :
    dist (curve d n x) (curve d n.succ x) ≤ d n := by
  have h₁ := curve_lip d n (x + d n) x
  have h₂ := curve_lip d n (x + -d n) x
  rw [add_sub_cancel_left, abs_of_nonneg (hd n)] at h₁
  rw [add_sub_cancel_left, abs_neg, abs_of_nonneg (hd n)] at h₂
  obtain ⟨hu,hu'⟩ := abs_le.mp h₁
  obtain ⟨hv,hv'⟩ := abs_le.mp h₂
  rw [Real.dist_eq]
  change |curve d n x - (1 / 2) * (curve d n (x + d n) + curve d n (x + -d n))| ≤ d n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma curve_support (hd : ∀ n, 0 ≤ d n) (n : ℕ) (x : ℝ)
    (hx : 1 / 256 + ∑ i ∈ Finset.range n, d i < |x|) : curve d n x = 0 := by
  induction n generalizing x with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at hx
    exact max_eq_right (sub_nonpos.mpr hx.le)
  | succ n ih =>
    rw [Finset.sum_range_succ] at hx
    have h₁ := abs_sub_abs_le_abs_sub x (x + d n)
    have h₂ := abs_sub_abs_le_abs_sub x (x + -d n)
    rw [show x - (x + d n) = -d n by ring, abs_neg, abs_of_nonneg (hd n)] at h₁
    rw [show x - (x + -d n) = d n by ring,abs_of_nonneg (hd n)] at h₂
    rw [curve, ih (x + d n) (by linarith), ih (x + -d n) (by linarith), add_zero, mul_zero]

lemma curve_zero (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256)
    (n : ℕ) (x : ℝ) (hx : 1 / 128 < |x|) : curve d n x = 0 := by
  have h := hs.sum_le_tsum (Finset.range n) (fun i _ => hd i)
  exact curve_support hd n x (by linarith)

lemma curve_integrable (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256)
    (n : ℕ) : Integrable (curve d n) := by
  apply (continuous_of_lip (curve_lip d n)).integrable_of_hasCompactSupport
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Icc (-(1 / 128 : ℝ)) (1 / 128), isCompact_Icc, fun x hx => ?_⟩
  exact curve_zero hd hs hb n x (lt_of_not_ge fun h => hx (mem_Icc.mpr (abs_le.mp h)))

/-- The limit is still continuous, compactly supported and positive at zero. -/
theorem limit_exists (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      0 < f 0 ∧ (∀ x, 1 / 128 < |x| → f x = 0) ∧
      ∀ x, Tendsto (fun n => curve d n x) atTop (𝓝 (f x)) := by
  have hlim (x : ℝ) : ∃ y, Tendsto (fun n => curve d n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (curve_dist hd x) hs)
  choose f hf using hlim
  refine ⟨f, continuous_of_lip (fun x y => ?_), fun x => ?_, fun x => ?_, ?_, fun x hx => ?_, hf⟩
  · exact le_of_tendsto ((hf x).sub (hf y)).abs (Eventually.of_forall fun n => curve_lip d n x y)
  · exact tendsto_nhds_unique (hf (-x))
      ((hf x).congr' (Eventually.of_forall fun n => (curve_even d n x).symm))
  · exact ge_of_tendsto (hf x) (Eventually.of_forall fun n => (curve_range d n x).1)
  · have h := dist_le_tsum_of_dist_le_of_tendsto₀ d (curve_dist hd 0) hs (hf 0)
    rw [Real.dist_eq,curve,abs_zero,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1 / 256)] at h
    linarith [(abs_le.mp h).2]
  · exact tendsto_nhds_unique (hf x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (curve_zero hd hs hb n x hx).symm))


/-- Symmetric averaging multiplies the Fourier transform by a cosine. -/
lemma fourier_step (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256)
    (n : ℕ) (v : ℝ) :
    rFourier (curve d (n+1)) v =
      (Real.cos (2 * π * d n * v) : ℂ) * rFourier (curve d n) v := by
  have hi := curve_integrable hd hs hb n
  have he : curve d (n+1) = fun x =>
      (1 / 2) * (curve d n (x + d n) + curve d n (x + -d n)) := by
    funext x
    rw [curve]
  rw [he, rFourier_const_mul, rFourier_add (hi.comp_add_right (d n))
    (hi.comp_add_right (-d n)), rFourier_shift, rFourier_shift,
    show 2 * π * -d n * v = -(2 * π * d n * v) by ring]
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg]
  ring

lemma fourier_abs (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256)
    (n : ℕ) (v : ℝ) :
    ‖rFourier (curve d n) v‖ =
      |∏ i ∈ Finset.range n, Real.cos (2 * π * d i * v)| * ‖rFourier (curve d 0) v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fourier_step hd hs hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, ih,
      Finset.prod_range_succ, abs_mul]
    ring

/-- A fixed compact interval dominates all the integrands. -/
theorem fourier_limit (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hb : ∑' n, d n < 1 / 256)
    {f : ℝ → ℝ} (hf : ∀ x, Tendsto (fun n => curve d n x) atTop (𝓝 (f x))) (v : ℝ) :
    Tendsto (fun n => rFourier (curve d n) v) atTop (𝓝 (rFourier f v)) := by
  let I := Icc (-(1 / 128 : ℝ)) (1 / 128)
  let B := I.indicator (fun _ : ℝ => (1 : ℝ))
  have hB : Integrable B := by
    exact (integrable_indicator_iff (show MeasurableSet I from measurableSet_Icc)).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)
  simp only [rFourier, Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  refine tendsto_integral_of_dominated_convergence B (fun n => ?_) hB (fun n => ?_) ?_
  · have h : Continuous (curve d n) := continuous_of_lip (curve_lip d n)
    apply Continuous.aestronglyMeasurable
    fun_prop
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (curve_range d n x).1]
    change curve d n x ≤ I.indicator (fun _ : ℝ => (1 : ℝ)) x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      exact (curve_range d n x).2
    have hx' : (1 / 128 : ℝ) < |x| := lt_of_not_ge fun h => hx (mem_Icc.mpr (abs_le.mp h))
    rw [indicator_of_notMem hx]
    exact (curve_zero hd hs hb n x hx').le
  filter_upwards with x
  exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hf x))

theorem from_product {b C a : ℝ} (hd : ∀ n, 0 ≤ d n) (hs : Summable d)
    (hb : ∑' n, d n < 1 / 256) (hC : 0 < C) (ha : 0 < a)
    (hp : ∀ v : ℝ, ∀ᶠ n : ℕ in atTop,
      |∏ i ∈ Finset.range n, Real.cos (2 * π * d i * v)| ≤ C * Real.exp (-a * |v| ^ b)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      0 < f 0 ∧ (∀ x, 1 / 128 < |x| → f x = 0) ∧
      ∃ C' a' : ℝ, 0 < C' ∧ 0 < a' ∧
        ∀ v, ‖rFourier f v‖ ≤ C' * Real.exp (-a' * |v| ^ b) := by
  obtain ⟨f,hfc,hfe,hfn,hfp,hfs,hf⟩ := limit_exists hd hs hb
  let M := ∫ x : ℝ, ‖(curve d 0 x : ℂ)‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨f,hfc,hfe,hfn,hfp,hfs,C * (M+1),a,by positivity,ha,fun v => ?_⟩
  have h0 : ‖rFourier (curve d 0) v‖ ≤ M := Real.norm_fourier_le_integral_norm
    (fun x => (curve d 0 x : ℂ)) v
  refine le_of_tendsto (fourier_limit hd hs hb hf v).norm ?_
  filter_upwards [hp v] with n hn
  rw [fourier_abs hd hs hb]
  calc
    _ ≤ C * Real.exp (-a * |v| ^ b) * (M + 1) :=
      mul_le_mul hn (h0.trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ZA02.SignMean

end
end

section
open MeasureTheory Set
open scoped Real FourierTransform
noncomputable section

namespace ZA02

theorem exists_bump {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ q h : ℝ → ℝ,
      (∀ l : ℕ, ContDiff ℝ l q) ∧
      (∀ x, q (-x) = q x) ∧
      (∀ x, 0 ≤ q x) ∧
      0 < q 0 ∧
      (∀ x, 1 / 16 < |x| → q x = 0) ∧
      (∀ v, 𝓕 (fun x => (q x : ℂ)) v = (h v : ℂ)) ∧
      (∀ v, 0 ≤ h v) ∧
      ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
        ∀ v, |h v| ≤ C * Real.exp (-a * |v| ^ b) := by
  obtain ⟨c,hc,hc1,hs,hwidth⟩ := SignMean.widths hb hb1
  obtain ⟨C,a,hC,ha,hprod⟩ := cos_product_decay hb hb1 hc hc1
  obtain ⟨f,hfc,hfe,hfn,hfp,hfs,C',a',hC',ha',hbound⟩ :=
    SignMean.from_product (b:=b) (d:=fun i => c / ((i : ℝ) + 1) ^ (1 / b))
      (fun i => by positivity) hs hwidth hC ha hprod
  exact smooth_bump hfc hfe hfn hfp hfs hC' ha' hbound

end ZA02
end
end

section
open MeasureTheory Set
open scoped Real FourierTransform SchwartzMap Topology ContDiff
noncomputable section
namespace ZA02

private theorem zaTheta_int_sum (f : 𝓢(ℝ, ℂ)) (he : ∀ v, f (-v) = f v)
    (h0 : f 0 = 0) :
    ∑' n : ℤ, f (n : ℝ) = 2 * ∑' n : ℕ, f ((n : ℝ) + 1) := by
  have hs : Summable fun n : ℤ => f (n : ℝ) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hs' : Summable fun n : ℕ => f (n : ℝ) := by
    simpa only [Function.comp_def, Int.cast_natCast] using
      hs.comp_injective (Nat.cast_injective (R := ℤ))
  have h := (tsum_nat_add_neg hs).symm
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, he, h0, add_zero, ← two_mul,
    tsum_mul_left] at h
  rw [h, hs'.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, h0, zero_add]

private theorem zaTheta_dilate (g : ℝ → ℂ) (x v : ℝ) :
    𝓕 (fun t : ℝ => g (t * Real.exp (-x))) v =
    (Real.exp x : ℂ) * 𝓕 g (v * Real.exp x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_right
    (fun t : ℝ => Complex.exp (↑(-2 * π * t * (v * Real.exp x)) * Complex.I) • g t)
    (Real.exp (-x))
  have hx (t : ℝ) :
      -2 * π * (t * Real.exp (-x)) * (v * Real.exp x) = -2 * π * t * v := by
    calc
      _ = -2 * π * t * v * (Real.exp (-x) * Real.exp x) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  simp only [hx, ← Real.exp_neg, neg_neg, abs_of_pos (Real.exp_pos _),
    Complex.real_smul] at h
  exact h

private theorem zaTheta_poisson {g G : ℝ → ℝ}
    (hg : ∀ l : ℕ, ContDiff ℝ l g)
    (he : ∀ x, g (-x) = g x) (hg0 : g 0 = 0)
    (hs : ∀ x, 9 / 16 < |x| → g x = 0)
    (hG : ∀ v, 𝓕 (fun x => (g x : ℂ)) v = (G v : ℂ))
    (hG0 : G 0 = 0) (x : ℝ) :
    (∑' n : ℕ, g (((n : ℝ) + 1) * Real.exp (-x))) =
    Real.exp x * ∑' n : ℕ, G (((n : ℝ) + 1) * Real.exp x) := by
  let f := fun t : ℝ => (g (t * Real.exp (-x)) : ℂ)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -Real.exp x) (b := Real.exp x))
    apply Function.support_subset_iff'.mpr
    intro t ht
    have ht' : Real.exp x < |t| :=
      lt_of_not_ge (fun h => ht (abs_le.mp h))
    have h : 9/16 < |t * Real.exp (-x)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv]
      exact lt_trans (by norm_num : (9:ℝ)/16 < 1) ((one_lt_div (Real.exp_pos x)).mpr ht')
    simp only [f, hs _ h, Complex.ofReal_zero]
  have hd : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_infty.mpr hg).comp
      (show ContDiff ℝ ∞ (fun t : ℝ => t * Real.exp (-x)) by fun_prop))
  let F := hc.toSchwartzMap hd
  have fe (v : ℝ) : F (-v) = F v := by
    change f (-v) = f v
    simp only [f, neg_mul, he]
  have f0 : F 0 = 0 := by
    change f 0 = 0
    simp only [f, zero_mul, hg0, Complex.ofReal_zero]
  have hat (v : ℝ) : 𝓕 F v = (Real.exp x : ℂ) * ↑(G (v * Real.exp x)) := by
    exact (zaTheta_dilate (fun t => (g t : ℂ)) x v).trans
      (congrArg (fun z : ℂ => (Real.exp x : ℂ) * z) (hG (v * Real.exp x)))
  have hat0 : 𝓕 F 0 = 0 := by
    rw [hat, zero_mul, hG0, Complex.ofReal_zero, mul_zero]
  have hate (v : ℝ) : 𝓕 F (-v) = 𝓕 F v := by
    change 𝓕 (F : ℝ → ℂ) (-v) = 𝓕 (F : ℝ → ℂ) v
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
    simp_rw [fe]
  have hp : (∑' n : ℤ, F n) = (∑' n : ℤ, 𝓕 F n) := by
    simpa using F.tsum_eq_tsum_fourier 0
  rw [zaTheta_int_sum F fe f0, zaTheta_int_sum (𝓕 F) hate hat0] at hp
  have eq := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hp
  simp_rw [hat, tsum_mul_left] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum]
  exact eq


private theorem zaTheta_smooth {g : ℝ → ℝ} {l : ℕ}
    (hg : ContDiff ℝ l g) (hs : ∀ x, 9 / 16 < |x| → g x = 0) :
    ContDiff ℝ l (fun x : ℝ => ∑' n : ℕ, g (((n : ℝ) + 1) * Real.exp (-x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (x+1))
  have hd : ContDiff ℝ l (fun y : ℝ =>
      ∑ n ∈ Finset.range N, g (((n : ℝ) + 1) * Real.exp (-y))) := by
    apply ContDiff.sum
    intro n _
    exact hg.comp (show ContDiff ℝ l (fun y : ℝ =>
      ((n : ℝ) + 1) * Real.exp (-y)) by fun_prop)
  apply hd.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show x < x + 1 by linarith)] with y hy
  apply tsum_eq_sum
  intro n hn
  have hn' : (N : ℝ) ≤ n := by
    exact_mod_cast (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))
  apply hs
  rw [abs_of_pos (by positivity), Real.exp_neg, ← div_eq_mul_inv]
  apply lt_trans (by norm_num : (9:ℝ)/16 < 1)
  exact (one_lt_div (Real.exp_pos y)).mpr
    ((Real.exp_lt_exp.mpr hy).trans (hN.trans (by linarith)))

private theorem zaTheta_geometry {g G : ℝ → ℝ}
    (hg : ∀ l : ℕ, ContDiff ℝ l g)
    (hs : ∀ x, 9 / 16 < |x| → g x = 0)
    (hp : ∀ x, 3 / 8 ≤ |x| → 0 ≤ g x)
    (hp' : 0 < g (3/8))
    (hGp : ∀ v, 2 < |v| → 0 ≤ G v)
    (hsum : ∀ x : ℝ, (∑' n : ℕ, g (((n : ℝ) + 1) * Real.exp (-x))) =
      Real.exp x * ∑' n : ℕ, G (((n : ℝ) + 1) * Real.exp x)) :
    let F := fun x : ℝ => Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x)
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    (∀ x, 0 ≤ F x) ∧
    (∃ x, 0 < F x) ∧
    (∀ x, x < 0 → F x = 0) := by
  intro F
  have hdual (x : ℝ) : F x = Real.exp (-(x/2)) *
      ∑' n : ℕ, g (((n : ℝ) + 1) * Real.exp (-x)) := by
    unfold F
    rw [hsum, ← mul_assoc, ← Real.exp_add, show -(x/2) + x = x/2 by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    rw [show F = (fun x : ℝ => Real.exp (-(x/2)) *
      ∑' n : ℕ, g (((n : ℝ) + 1) * Real.exp (-x))) from funext hdual]
    exact ContDiff.mul (by fun_prop) (zaTheta_smooth (hg l) hs)
  · intro x
    by_cases hx : 2 < Real.exp x
    · refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n => hGp _ ?_))
      rw [abs_of_pos (by positivity)]
      exact hx.trans_le (le_mul_of_one_le_left (Real.exp_pos _).le (by simp))
    · rw [hdual]
      refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n => hp _ ?_))
      rw [abs_of_pos (by positivity), Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _)]
      linarith [le_of_not_gt hx, Nat.cast_nonneg (α := ℝ) n]
  · refine ⟨-Real.log (3/8), ?_⟩
    rw [hdual, neg_neg, Real.exp_log (by norm_num : (0:ℝ) < 3/8)]
    apply mul_pos (Real.exp_pos _)
    rw [tsum_eq_single 0]
    · simpa only [Nat.cast_zero, zero_add, one_mul] using hp'
    · intro n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply hs
      rw [abs_of_pos (by positivity)]
      linarith
  · intro x hx
    rw [hdual]
    have hz (n : ℕ) : g (((n : ℝ) + 1) * Real.exp (-x)) = 0 := by
      apply hs
      rw [abs_of_pos (by positivity)]
      exact lt_trans (by norm_num : (9:ℝ)/16 < 1)
        ((Real.one_lt_exp_iff.mpr (neg_pos.mpr hx)).trans_le
          (le_mul_of_one_le_left (Real.exp_pos _).le (by simp)))
    simp only [hz, tsum_zero, mul_zero]


theorem theta_properties {b : ℝ} (hb : 0 < b) {g G : ℝ → ℝ}
    (hg : ∀ l : ℕ, ContDiff ℝ l g)
    (he : ∀ x, g (-x) = g x) (hg0 : g 0 = 0)
    (hs : ∀ x, 9 / 16 < |x| → g x = 0)
    (hp : ∀ x, 3 / 8 ≤ |x| → 0 ≤ g x)
    (hp' : 0 < g (3/8))
    (hG : ∀ v, 𝓕 (fun x => (g x : ℂ)) v = (G v : ℂ))
    (hGc : Continuous G) (hG0 : G 0 = 0)
    (hGp : ∀ v, 2 < |v| → 0 ≤ G v)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) :
    let F := fun x : ℝ => Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x)
    (∀ l : ℕ, ContDiff ℝ l F) ∧
    (∀ x, 0 ≤ F x) ∧
    (∃ x, 0 < F x) ∧
    (∀ x, x < 0 → F x = 0) ∧
    ∃ C' a' : ℝ, 0 < C' ∧ 0 < a' ∧
      ∀ x : ℝ, 0 ≤ x → F x ≤ C' * Real.exp (-a' * Real.exp (b*x)) := by
  let Gc : ContinuousMap ℝ ℝ := ⟨G, hGc⟩
  have h := zaTheta_geometry (G := Gc) hg hs hp hp' hGp (zaTheta_poisson hg he hg0 hs hG hG0)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, theta_decay hb hC ha hbound⟩

end ZA02
end
end

section
open MeasureTheory Set Filter
open scoped Real Topology
noncomputable section
namespace ZA02

namespace ZaM

variable {f : ℝ → ℝ} {a b C : ℝ}

/-- A linear exponent is absorbed by the double exponential on the right. -/
lemma envelope (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → t*x + -a * Real.exp (b*x) ≤ M + -x := by
  let k := (|t| + 1) / (a*b)
  have hk : 0 < k := by unfold k; positivity
  have he : a*k*b = |t|+1 := by unfold k; field_simp
  refine ⟨a*k*Real.log k, fun x hx => ?_⟩
  have h := Real.add_one_le_exp (b*x - Real.log k)
  rw [Real.exp_sub,Real.exp_log hk] at h
  have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp h) ha.le
  have ht := mul_le_mul_of_nonneg_right (le_abs_self t) hx
  nlinarith [congrArg (fun y => y*x) he, mul_pos ha hk]

lemma weighted_pos (hf : Continuous f) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a * Real.exp (b*x))) (t : ℝ) :
    IntegrableOn (fun x => Real.exp (t*x) * |f x|) (Ici 0) := by
  obtain ⟨M,hM⟩ := envelope ha hb t
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  refine Integrable.mono' (hbase.const_mul (C*Real.exp M)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  change 0 ≤ x at hx
  change ‖Real.exp (t*x) * |f x|‖ ≤ C * Real.exp M * Real.exp (-x)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (t*x) * (C * Real.exp (-a * Real.exp (b*x))) :=
      mul_le_mul_of_nonneg_left (hbound x hx) (Real.exp_pos _).le
    _ = C * Real.exp (t*x + -a * Real.exp (b*x)) := by rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (M + -x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM x hx)) hC.le
    _ = _ := by rw [Real.exp_add,mul_assoc]

lemma weighted (hf : Continuous f) (hs : ∀ x, x < 0 → f x = 0)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a * Real.exp (b*x))) (t : ℝ) :
    Integrable (fun x => Real.exp (t*x) * |f x|) := by
  apply (weighted_pos hf ha hb hC hbound t).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [hs x (lt_of_not_ge hx)]

def integrand (f : ℝ → ℝ) (j : ℕ) (z : ℂ) (x : ℝ) :=
  (x:ℂ)^j * Complex.exp ((z-1/2)*x) * f x

lemma norm_le (hs : ∀ x, x < 0 → f x = 0)
    (j : ℕ) (z : ℂ) (t : ℝ) (ht : (z-1/2).re ≤ t) (x : ℝ) :
    ‖integrand f j z x‖ ≤ Real.exp (((j:ℝ)+t)*x) * |f x| := by
  rcases lt_or_ge x 0 with h|h
  · simp [integrand,hs x h]
  simp only [integrand,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [abs_of_nonneg h,add_mul,Real.exp_add,Real.exp_nat_mul]
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ h hx j)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht h))
      (Real.exp_pos _).le (by positivity)) (abs_nonneg _)

lemma integrable (hf : Continuous f) (hs : ∀ x, x < 0 → f x = 0)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a * Real.exp (b*x)))
    (j : ℕ) (s : ℂ) : Integrable (integrand f j s) := by
  exact (weighted hf hs ha hb hC hbound ((j:ℝ)+(s-1/2).re)).mono'
    (by unfold integrand; fun_prop)
    (ae_of_all _ (norm_le hs j s _ le_rfl))

lemma deriv (hf : Continuous f) (hs : ∀ x, x < 0 → f x = 0)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a * Real.exp (b*x)))
    (j : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ x, integrand f j z x) (∫ x, integrand f (j+1) s x) s := by
  let t := (s-1/2).re + 1
  have hn : {z : ℂ | (z-1/2).re < t} ∈ 𝓝 s :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show (s-1/2).re < t by unfold t; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand f j) (F' := integrand f (j+1)) hn ?_
    (integrable hf hs ha hb hC hbound j s) ?_ ?_
    (weighted hf hs ha hb hC hbound (((j+1:ℕ):ℝ)+t)) ?_).2
  · exact .of_forall fun z => by unfold integrand; fun_prop
  · unfold integrand; fun_prop
  · exact ae_of_all _ fun x z hz => norm_le hs (j+1) z t
      (le_of_lt (show (z-1/2).re < t from hz)) x
  · refine ae_of_all _ fun x z _ => ?_
    unfold integrand
    have h := ((((hasDerivAt_id' z).sub_const (1/2 : ℂ)).mul_const (x:ℂ)).cexp.const_mul
      ((x:ℂ)^j)).mul_const (f x : ℂ)
    convert h using 1
    ring

end ZaM

theorem moment_analytic {f : ℝ → ℝ} {a b C : ℝ} (hf : Continuous f)
    (hs : ∀ x, x < 0 → f x = 0) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hbound : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * Real.exp (-a * Real.exp (b*x))) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∫ x : ℝ, Complex.exp ((z-1/2)*x) * f x) s ∧
      ∀ j : ℕ, iteratedDeriv j (fun z : ℂ => ∫ x : ℝ, Complex.exp ((z-1/2)*x) * f x) s =
        ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x := by
  let J (j : ℕ) (z : ℂ) := ∫ x, ZaM.integrand f j z x
  have hd (j : ℕ) (z : ℂ) : HasDerivAt (J j) (J (j+1) z) z :=
    ZaM.deriv hf hs ha hb hC hbound j z
  have h0 : (fun z : ℂ => ∫ x : ℝ, Complex.exp ((z-1/2)*x) * f x) = J 0 := by
    simp [J,ZaM.integrand]
  rw [h0]
  have hd' : Differentiable ℂ (J 0) := fun z => (hd 0 z).differentiableAt
  refine ⟨hd'.analyticAt s, fun j => ?_⟩
  have he : iteratedDeriv j (J 0) = J j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun z => (hd j z).deriv
  rw [he]
  rfl

end ZA02
end
end

section
open MeasureTheory Set Filter
open scoped Real Topology
noncomputable section
namespace ZA02

namespace ZaV

variable {G F : ℝ → ℝ} {a b C : ℝ} {s : ℂ}

def mass (G : ℝ → ℝ) (t x : ℝ) := Real.exp (t*x) * |G (Real.exp x)|
def term (G : ℝ → ℝ) (s : ℂ) (x : ℝ) := Complex.exp (s*x) * G (Real.exp x)
def H (G : ℝ → ℝ) (s : ℂ) := ∫ x, term G s x
def J (F : ℝ → ℝ) (s : ℂ) := ∫ x : ℝ, Complex.exp ((s-1/2)*x) * F x

lemma int_mass (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) {t : ℝ} (ht : 0 < t) :
    Integrable (mass G t) := by
  rw [← integrableOn_univ,← @Iic_union_Ici _ _ (0 : ℝ),integrableOn_union]
  constructor
  · refine Integrable.mono' ((integrableOn_exp_mul_Iic ht 0).const_mul C)
      (by unfold mass; fun_prop) ?_
    refine ae_of_all _ fun x => ?_
    change ‖mass G t x‖ ≤ C * Real.exp (t*x)
    have hp : Real.exp (-a * |Real.exp x| ^ b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hle : |G (Real.exp x)| ≤ C := (hbound _).trans (mul_le_of_le_one_right hC.le hp)
    unfold mass
    rw [Real.norm_of_nonneg (by positivity),mul_comm C]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  · refine ZaM.weighted_pos (f:=fun x => G (Real.exp x)) (by fun_prop) ha hb hC ?_ t
    intro x _
    have h := hbound (Real.exp x)
    rwa [abs_of_pos (Real.exp_pos x),← Real.exp_mul,mul_comm x] at h

lemma int_term (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) (hs : 0 < s.re) :
    Integrable (term G s) := by
  refine (int_mass hb hGc hC ha hbound hs).mono' (by unfold term; fun_prop) ?_
  exact ae_of_all _ fun x => by simp [term,mass,Complex.norm_exp,Complex.mul_re]

lemma local_bound {d t : ℝ} (hd : 0 < d) (hlo : 3*d < t) (hhi : t < 5*d) (x : ℝ) :
    |x| * Real.exp (t*x) ≤ d⁻¹ * (Real.exp (2*d*x) + Real.exp (6*d*x)) := by
  rw [← div_eq_inv_mul,le_div_iff₀ hd]
  have hu : d*|x| ≤ Real.exp (d*|x|) := by linarith [Real.add_one_le_exp (d*|x|)]
  calc
    _ = d * |x| * Real.exp (t*x) := by ring
    _ ≤ Real.exp (d*|x|) * Real.exp (t*x) :=
      mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ = Real.exp (d*|x| + t*x) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      rcases le_total x 0 with h|h
      · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        rw [abs_of_nonpos h]
        nlinarith [mul_le_mul_of_nonpos_right hlo.le h]
      · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
        rw [abs_of_nonneg h]
        nlinarith [mul_le_mul_of_nonneg_right hhi.le h]

lemma diff_H (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) (hs : 0 < s.re) :
    DifferentiableAt ℂ (H G) s := by
  let d := s.re/4
  have hd : 0 < d := by unfold d; positivity
  have hn : {z : ℂ | 3*d < z.re ∧ z.re < 5*d} ∈ 𝓝 s := by
    apply IsOpen.mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
    change 3*d < s.re ∧ s.re < 5*d
    unfold d
    constructor <;> linarith
  have hu : Integrable (fun x => d⁻¹ * (mass G (2*d) x + mass G (6*d) x)) :=
    ((int_mass hb hGc hC ha hbound (by positivity : 0 < 2*d)).add
      (int_mass hb hGc hC ha hbound (by positivity : 0 < 6*d))).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=term G) (F':=fun z x => (x:ℂ) * term G z x) hn ?_
    (int_term hb hGc hC ha hbound hs) ?_ ?_ hu ?_).2.differentiableAt
  · exact .of_forall fun z => by unfold term; fun_prop
  · unfold term; fun_prop
  · refine ae_of_all _ fun x z hz => ?_
    simp only [term,mass,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    convert mul_le_mul_of_nonneg_right (local_bound hd hz.1 hz.2 x)
      (abs_nonneg (G (Real.exp x))) using 1 <;> ring
  · refine ae_of_all _ fun x z _ => ?_
    unfold term
    convert (((hasDerivAt_id' z).mul_const (x:ℂ)).cexp.mul_const (G (Real.exp x):ℂ))
      using 1
    ring

lemma analytic_H (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b)) :
    AnalyticOnNhd ℂ (H G) {z : ℂ | 0 < z.re} := by
  have hd : DifferentiableOn ℂ (H G) {z : ℂ | 0 < z.re} :=
    fun _ hz => (diff_H hb hGc hC ha hbound hz).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

def coeff (s : ℂ) (n : ℕ) : ℂ := 1 / (((n:ℝ)+1 : ℝ):ℂ)^s

def shifted (G : ℝ → ℝ) (s : ℂ) (n : ℕ) (x : ℝ) :=
  coeff s n * term G s (Real.log ((n:ℝ)+1) + x)

lemma shifted_eq (n : ℕ) (x : ℝ) :
    shifted G s n x = Complex.exp (s*x) * G (((n:ℝ)+1)*Real.exp x) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hne : (((n:ℝ)+1 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold shifted coeff term
  rw [Complex.cpow_def_of_ne_zero hne,← Complex.ofReal_log hp.le,one_div,
    ← Complex.exp_neg,Real.exp_add,Real.exp_log hp,Complex.ofReal_add,← mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

lemma shifted_tsum (hF : ∀ x, F x = Real.exp (x/2) *
    ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x)) (s : ℂ) (x : ℝ) :
    Complex.exp ((s-1/2)*x) * F x = ∑' n, shifted G s n x := by
  simp_rw [shifted_eq]
  rw [tsum_mul_left,hF,Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_ofNat,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

lemma coeff_summable (hs : 1 < s.re) : Summable (coeff s) := by
  have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  refine h.congr fun n => ?_
  simp [coeff]

lemma shifted_norm (hs : 1 < s.re) (G : ℝ → ℝ) :
    Summable (fun n => ∫ x, ‖shifted G s n x‖) := by
  have he (n : ℕ) : (∫ x, ‖shifted G s n x‖) =
      ‖coeff s n‖ * ∫ x, ‖term G s x‖ := by
    simp only [shifted,norm_mul]
    rw [integral_const_mul,integral_add_left_eq_self
      (fun x => ‖term G s x‖) (Real.log ((n:ℝ)+1))]
  simp_rw [he]
  exact (coeff_summable hs).norm.mul_right _

lemma shifted_integral (G : ℝ → ℝ) (s : ℂ) (n : ℕ) :
    (∫ x, shifted G s n x) = coeff s n * H G s := by
  unfold H shifted
  rw [integral_const_mul,integral_add_left_eq_self]

/-- The identity in the half-plane of absolute convergence. -/
lemma factor_abs (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b))
    (hF : ∀ x, F x = Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x))
    (hs : 1 < s.re) : J F s = riemannZeta s * H G s := by
  have ht := int_term hb hGc hC ha hbound (show 0 < s.re by linarith)
  have hint (n) : Integrable (shifted G s n) :=
    (ht.comp_add_left (Real.log ((n:ℝ)+1))).const_mul _
  have hc : ∑' n, coeff s n = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp [coeff]
  unfold J
  simp_rw [shifted_tsum hF s]
  rw [← integral_tsum_of_summable_integral_norm hint (shifted_norm hs G)]
  simp_rw [shifted_integral]
  rw [tsum_mul_right,hc]

/-- Removing the pole allows continuation on a convex open half-plane. -/
lemma factor_local (hb : 0 < b) (hGc : Continuous G) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b))
    (hF : ∀ x, F x = Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x))
    (hJ : ∀ z, AnalyticAt ℂ (J F) z) (hs : 0 < s.re) (hs' : s.re < 1) :
    J F =ᶠ[𝓝 s] riemannZeta * H G := by
  let L (z : ℂ) := (z-1) * J F z
  let R (z : ℂ) := riemannZeta₁ z * H G z
  have hL : AnalyticOnNhd ℂ L {z : ℂ | 0 < z.re} :=
    fun z _ => (analyticAt_id.sub analyticAt_const).mul (hJ z)
  have hR : AnalyticOnNhd ℂ R {z : ℂ | 0 < z.re} :=
    fun z hz => (differentiable_riemannZeta₁.analyticAt z).mul
      (analytic_H hb hGc hC ha hbound z hz)
  have hζ (z : ℂ) (hne : z ≠ 1) : (z-1) * riemannZeta z = riemannZeta₁ z := by
    rw [riemannZeta_eq_inv_sub_mul hne,mul_inv_cancel_left₀ (sub_ne_zero.mpr hne)]
  have ht : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by change (1:ℝ) < (2:ℂ).re; norm_num)
  have he : L =ᶠ[𝓝 (2:ℂ)] R := by
    filter_upwards [ht] with z hz
    change 1 < z.re at hz
    have hne : z ≠ 1 := by rintro rfl; simp at hz
    unfold L R
    rw [factor_abs hb hGc hC ha hbound hF hz,← mul_assoc,hζ z hne]
  have hall := hL.eqOn_of_preconnected_of_eventuallyEq hR
    (convex_halfSpace_re_gt 0).isPreconnected
    (by change (0:ℝ) < (2:ℂ).re; norm_num) he
  have hlo : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hhi : {z : ℂ | z.re < 1} ∈ 𝓝 s :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs'
  filter_upwards [hlo,hhi] with z hz hz'
  change z.re < 1 at hz'
  have hne : z ≠ 1 := by rintro rfl; simp at hz'
  change J F z = riemannZeta z * H G z
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [← mul_assoc,hζ z hne]
  exact hall hz

lemma order_finite (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected
    (x:=0) (by simp) hs ?_
  have hne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  rw [analyticOrderAt_eq_zero.mpr (.inr hne)]
  simp

end ZaV

theorem theta_vanish {b : ℝ} (hb : 0 < b) {G : ℝ → ℝ}
    (hGc : Continuous G)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b))
    {F : ℝ → ℝ}
    (hF : ∀ x, F x = Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x))
    (hFc : Continuous F) (hs : ∀ x, x < 0 → F x = 0)
    {C' a' : ℝ} (hC' : 0 < C') (ha' : 0 < a')
    (hbound' : ∀ x : ℝ, 0 ≤ x → |F x| ≤ C' * Real.exp (-a' * Real.exp (b*x))) :
    ∀ s : ℂ, (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) →
      0 < analyticOrderNatAt riemannZeta s ∧
      ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s →
        (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * F x) = 0 := by
  rintro s ⟨hlo,hhi,hzero⟩
  have hne : s ≠ 1 := by rintro rfl; simp at hhi
  have hz := analyticOn_riemannZeta s hne
  have hn := ZaV.order_finite hne
  have hJ (z : ℂ) : AnalyticAt ℂ (ZaV.J F) z :=
    (moment_analytic hFc hs ha' hb hC' hbound' z).1
  have hH := ZaV.analytic_H hb hGc hC ha hbound s hlo
  have he := ZaV.factor_local hb hGc hC ha hbound hF hJ hlo hhi
  constructor
  · refine Nat.pos_of_ne_zero (fun h => hz.analyticOrderAt_ne_zero.mpr hzero ?_)
    rw [← Nat.cast_analyticOrderNatAt hn,h,Nat.cast_zero]
  · have hle : (analyticOrderNatAt riemannZeta s : ℕ∞) ≤ analyticOrderAt (ZaV.J F) s := by
      rw [Nat.cast_analyticOrderNatAt hn,analyticOrderAt_congr he,analyticOrderAt_mul hz hH]
      exact le_self_add
    intro j hj
    rw [← (moment_analytic hFc hs ha' hb hC' hbound' s).2 j]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hJ s)).mp hle j hj

end ZA02
end
end

section
open MeasureTheory Set
open scoped Real FourierTransform
noncomputable section
namespace ZA02

theorem exists_kernel {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ g G : ℝ → ℝ,
      (∀ l : ℕ, ContDiff ℝ l g) ∧
      (∀ x, g (-x) = g x) ∧
      g 0 = 0 ∧
      (∀ x, 9 / 16 < |x| → g x = 0) ∧
      (∀ x, 3 / 8 ≤ |x| → 0 ≤ g x) ∧
      0 < g (3/8) ∧
      (∀ v, 𝓕 (fun x => (g x : ℂ)) v = (G v : ℂ)) ∧
      Continuous G ∧
      G 0 = 0 ∧
      (∀ v, 2 < |v| → 0 ≤ G v) ∧
      ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
        ∀ v, |G v| ≤ C * Real.exp (-a * |v| ^ b) := by
  obtain ⟨q, h, hq, he, hn, hp, hs, hF, hh, C, a, hC, ha, hbound⟩ := exists_bump hb hb1
  exact kernel_from_bump hq he hn hp hs hF hh hC ha hbound

theorem attainable_lower :
    ∀ b : ℝ, 0 < b → b < 1 →
      ∃ f : ℝ → ℝ, (∀ l : ℕ, ContDiff ℝ l f) ∧
      ((∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1) ∧
      (∀ x, x < 0 → f x = 0) ∧
      (∀ s : ℂ, (0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) →
        0 < analyticOrderNatAt riemannZeta s ∧
        ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s →
          (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x) = 0) ∧
      ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ x : ℝ, 0 ≤ x → f x ≤ D * Real.exp (-c * Real.exp (b*x)) := by
  intro b hb hb1
  obtain ⟨g, G, hg, he, hg0, hs, hp, hp', hG, hGc, hG0, hGp, C, a, hC, ha, hbound⟩ :=
    exists_kernel hb hb1
  let F := fun x : ℝ => Real.exp (x/2) * ∑' n : ℕ, G (((n:ℝ)+1) * Real.exp x)
  obtain ⟨hf, hn, hpos, hzero, C', a', hC', ha', hd⟩ :=
    theta_properties hb hg he hg0 hs hp hp' hG hGc hG0 hGp hC ha hbound
  have hd' : ∀ x : ℝ, 0 ≤ x → |F x| ≤ C' * Real.exp (-a' * Real.exp (b*x)) := by
    intro x hx
    have hx' : 0 ≤ F x := hn x
    rw [abs_of_nonneg hx']
    exact hd x hx
  have hv := theta_vanish hb hGc hC ha hbound (F := F) (fun _ => rfl)
    (hf 0).continuous hzero hC' ha' hd'
  exact theta_normalize hb hf hn hpos hzero hC' ha' hd hv

end ZA02
end
end

section
namespace ZA02.Upper

open Real

/-- Comparing successive Jensen means on a geometric sequence preserves the
leading coefficient, even when the ratio of the radii is arbitrarily close to one. -/
theorem grid {A : ℝ → ℝ} {b K L : ℝ} (hb : 1 < b)
    (upper : ∀ R : ℝ, 4 ≤ R → b * A R ≤ R * log R + K * R)
    (lower : ∀ R c : ℝ, 4 ≤ R → 1 < c →
      log c * (R * log R - L * R) ≤ A (c * R) - A R) : False := by
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have hp : 0 < c := zero_lt_one.trans hc
  have hl : 0 < log c := log_pos hc
  have hbp : 0 < b := zero_lt_one.trans hb
  have hcl : c - 1 ≤ c * log c := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at h'
    linarith only [h']
  let M := c * log c * (L + 1) / (c - 1)
  let H := fun R : ℝ => c * A R - R * log R + M * R
  have step (R : ℝ) (hr : 4 ≤ R) : H R ≤ H (c * R) := by
    have hr1 : 1 ≤ R := by linarith
    have hrp := zero_lt_one.trans_le hr1
    have hm : M * (c - 1) = c * log c * (L + 1) :=
      div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
    dsimp only [H]
    rw [log_mul hp.ne' hrp.ne']
    linarith only [mul_le_mul_of_nonneg_left (lower R c hr hc) hp.le,
      mul_le_mul_of_nonneg_right hcl (mul_nonneg hrp.le (log_nonneg hr1)),
      congrArg (fun v : ℝ => v * R) hm]
  have hR (n : ℕ) : 4 ≤ 4 * c ^ n :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hc.le)
  have mono (n : ℕ) : H 4 ≤ H (4 * c ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show 4 * (c ^ n * c) = c * (4 * c ^ n) by ring]
      exact ih.trans (step _ (hR n))
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((c * K + b * M + b * |H 4|) / ((b - c) * log c))
  have hn' := (div_lt_iff₀ (mul_pos (sub_pos.mpr hcb) hl)).mp hn
  let R := 4 * c ^ n
  have hr : 4 ≤ R := hR n
  have hr1 : 1 ≤ R := by linarith
  have hrp := zero_lt_one.trans_le hr1
  have hlog : (n : ℝ) * log c ≤ log R := by
    dsimp only [R]
    rw [log_mul (by norm_num) (pow_pos hp n).ne', log_pow]
    exact le_add_of_nonneg_left (log_nonneg (by norm_num))
  have hlarge : c * K + b * M + b * |H 4| < (b - c) * log R := by
    linarith only [hn', mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hcb.le)]
  have habs : -(|H 4| * R) ≤ H R :=
    (neg_le_neg (le_mul_of_one_le_right (abs_nonneg _) hr1)).trans
      ((neg_abs_le (H 4)).trans (mono n))
  have hbad := mul_le_mul_of_nonneg_left habs hbp.le
  change b * -(|H 4| * R) ≤ b * (c * A R - R * log R + M * R) at hbad
  linarith only [hbad, mul_lt_mul_of_pos_right hlarge hrp,
    mul_le_mul_of_nonneg_left (upper R hr) hp.le]

noncomputable def loss : ℝ :=
  1 + log 2 + |log (2 * π * exp 1)| + 12 * π

/-- The error in the explicit positive-ordinate zero count and the loss
of one unit of height are both absorbed by a fixed linear term. -/
theorem count_lower {R N : ℝ} (hr : 4 ≤ R)
    (h : |N - ((R - 1) / (2 * π) * log ((R - 1) / (2 * π * exp 1)) + 7 / 8)| ≤
      0.2 * log (R - 1) + 5) :
    R * log R - loss * R ≤ 2 * π * N := by
  have hR : 0 < R := by linarith
  have hT : 0 < R - 1 := by linarith
  have hp : 0 < 2 * π := by positivity
  have hd : 0 < 2 * π * exp 1 := by positivity
  have hlog : log R ≤ log 2 + log (R - 1) := by
    rw [← log_mul (by norm_num) hT.ne']
    exact log_le_log hR (by linarith)
  have hmain :
      R * log R - (1 + log 2 + |log (2 * π * exp 1)|) * R ≤
        (R - 1) * log ((R - 1) / (2 * π * exp 1)) := by
    rw [log_div hT.ne' hd.ne']
    linarith only [mul_le_mul_of_nonneg_left hlog hT.le,
      mul_le_mul_of_nonneg_left (le_abs_self (log (2 * π * exp 1))) hT.le,
      abs_nonneg (log (2 * π * exp 1)), log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
      log_le_self hR.le]
  have herr : 0.2 * log (R - 1) + 5 ≤ 6 * R := by
    linarith only [log_le_self hT.le, hr]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (h.trans herr)).1 hp.le
  have heq : 2 * π * ((R - 1) / (2 * π)) = R - 1 := mul_div_cancel₀ _ hp.ne'
  unfold loss
  linarith only [hh, hp, hmain,
    congrArg (fun v : ℝ => v * log ((R - 1) / (2 * π * exp 1))) heq]

end ZA02.Upper

namespace ZA02.Upper

open Real Metric MeromorphicOn
open scoped ComplexConjugate

noncomputable def jterm (F : ℂ → ℂ) (d : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  divisor F (closedBall d |r|) z * log (r * ‖d - z‖⁻¹)

theorem jterm_finite (F : ℂ → ℂ) (d : ℂ) (r : ℝ) :
    (Function.support (jterm F d r)).Finite := by
  refine ((divisor F (closedBall d |r|)).finiteSupport (isCompact_closedBall ..)).subset ?_
  intro z hz
  simp only [Function.mem_support, jterm] at hz ⊢
  exact fun he => hz (by rw [he, Int.cast_zero, zero_mul])

theorem order_finite {F : ℂ → ℂ} {d : ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (hd : F d ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF w
  apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ d) (Set.mem_univ z)
  rw [(hF d).analyticOrderAt_eq_zero.mpr hd]
  simp

theorem jterm_inside {F : ℂ → ℂ} {d z : ℂ} {r : ℝ}
    (hF : ∀ z, AnalyticAt ℂ F z) (hd : F d ≠ 0) (hz : z ∈ closedBall d |r|) :
    jterm F d r z = analyticOrderNatAt F z * log (r * ‖d - z‖⁻¹) := by
  have ha : AnalyticOnNhd ℂ F (closedBall d |r|) := fun w _ => hF w
  unfold jterm
  rw [ha.divisor_apply hz, ← Nat.cast_analyticOrderNatAt (order_finite hF hd z),
    ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]

theorem jterm_outside {F : ℂ → ℂ} {d z : ℂ} {r : ℝ} (hz : z ∉ closedBall d |r|) :
    jterm F d r z = 0 := by
  simp [jterm, hz]

theorem jterm_nonneg {F : ℂ → ℂ} {d : ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (hd : F d ≠ 0)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : 0 ≤ jterm F d r z := by
  by_cases hz : z ∈ closedBall d |r|
  · rw [jterm_inside hF hd hz]
    by_cases h : d = z
    · simp [h]
    apply mul_nonneg (by positivity)
    rw [← div_eq_mul_inv]
    apply log_nonneg
    rw [one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
    simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hz
  · rw [jterm_outside hz]

theorem jterm_increment {F : ℂ → ℂ} {d z : ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hd : F d ≠ 0) {r c : ℝ} (hr : 0 < r) (hc : 1 < c) (hz : z ∈ closedBall d |r|) :
    jterm F d (c * r) z - jterm F d r z = analyticOrderNatAt F z * log c := by
  have hp := zero_lt_one.trans hc
  have hz' : z ∈ closedBall d |c * r| := by
    apply closedBall_subset_closedBall _ hz
    rw [abs_of_pos hr, abs_of_pos (mul_pos hp hr)]
    exact le_mul_of_one_le_left hr.le hc.le
  rw [jterm_inside hF hd hz', jterm_inside hF hd hz]
  by_cases h : d = z
  · subst z
    simp [analyticOrderNatAt, (hF d).analyticOrderAt_eq_zero.mpr hd]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [mul_assoc c r, log_mul hp.ne' (mul_ne_zero hr.ne' (inv_ne_zero hn))]
  ring

/-- A lower bound on the increment of the Jensen average from the zeros in a
finite subset of the smaller disk. No condition is imposed on the boundary. -/
theorem jensen_increment {F : ℂ → ℂ} {d : ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hd : F d ≠ 0) {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (W : Finset ℂ) (hw : ∀ z ∈ W, z ∈ closedBall d r) :
    (∑ z ∈ W, (analyticOrderNatAt F z : ℝ)) * log c ≤
      circleAverage (fun z => log ‖F z‖) d (c * r) -
      circleAverage (fun z => log ‖F z‖) d r := by
  classical
  have formula (v : ℝ) : circleAverage (fun z => log ‖F z‖) d v =
      (∑ᶠ z, jterm F d v z) + log ‖F d‖ :=
    AnalyticOnNhd.circleAverage_log_norm (fun w _ => hF w) hd
  let U := W ∪ ((jterm_finite F d (c * r)).union (jterm_finite F d r)).toFinset
  have hul : Function.support (jterm F d (c * r)) ⊆ (U : Set ℂ) := by
    intro z hz
    exact Finset.mem_union.mpr (.inr (Set.Finite.mem_toFinset _ |>.mpr (.inl hz)))
  have hur : Function.support (jterm F d r) ⊆ (U : Set ℂ) := by
    intro z hz
    exact Finset.mem_union.mpr (.inr (Set.Finite.mem_toFinset _ |>.mpr (.inr hz)))
  rw [formula, formula, add_sub_add_right_eq_sub, finsum_eq_sum_of_support_subset _ hul,
    finsum_eq_sum_of_support_subset _ hur, ← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ = ∑ z ∈ W, (jterm F d (c * r) z - jterm F d r z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      exact (jterm_increment hF hd hr hc (by rw [abs_of_pos hr]; exact hw z hz)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
      intro z _ _
      by_cases hz : z ∈ closedBall d |r|
      · rw [jterm_increment hF hd hr hc hz]
        exact mul_nonneg (by positivity) (log_nonneg hc.le)
      · rw [jterm_outside hz, sub_zero]
        exact jterm_nonneg hF hd (mul_pos (zero_lt_one.trans hc) hr) z

theorem order_lower {F : ℂ → ℂ} {d z : ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hd : F d ≠ 0) {m : ℕ} (hv : ∀ j < m, iteratedDeriv j F z = 0) :
    m ≤ analyticOrderNatAt F z := by
  have h := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF z)).mpr hv
  rw [← Nat.cast_analyticOrderNatAt (order_finite hF hd z)] at h
  exact_mod_cast h

theorem strip_mem {z : ℂ} {r : ℝ} (ha : 0 < z.re) (hb : z.re < 1)
    (hi : |z.im| ≤ r - 1) : z ∈ closedBall (1 / 2 : ℂ) r := by
  rw [mem_closedBall, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have he : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩ : |z.re - 1 / 2| ≤ 1) hi).trans
    (by linarith)

/-- Each positive ordinate contributes its own multiplicity and that of the
reflected zero, whose multiplicity is bounded using the reflected moments. -/
theorem paired_jensen {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hd : F (1 / 2) ≠ 0) {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (Z : Finset ℂ) (m : ℂ → ℕ)
    (hz : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ r - 1)
    (hv : ∀ z ∈ Z, ∀ j < m z, iteratedDeriv j F z = 0 ∧ iteratedDeriv j F (conj z) = 0) :
    2 * (∑ z ∈ Z, (m z : ℝ)) * log c ≤
      circleAverage (fun z => log ‖F z‖) (1 / 2) (c * r) -
      circleAverage (fun z => log ‖F z‖) (1 / 2) r := by
  classical
  have hdis : Disjoint Z (Z.image conj) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz₁ hz₂
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz₂
    have hh := (hz _ hz₁).2.2.1
    rw [Complex.conj_im] at hh
    exact (not_lt.mpr (neg_nonpos.mpr (hz w hw).2.2.1.le)) hh
  have hw : ∀ z ∈ Z ∪ Z.image conj, z ∈ closedBall (1 / 2 : ℂ) r := by
    intro z h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨ha, hb, hi, hj⟩ := hz z h
      exact strip_mem ha hb (by rwa [abs_of_pos hi])
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb, hi, hj⟩ := hz w hw
      exact strip_mem ha hb (by rwa [Complex.conj_im, abs_neg, abs_of_pos hi])
  apply le_trans _ (jensen_increment hF hd hr hc _ hw)
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hc.le)
  rw [Finset.sum_union hdis, Finset.sum_image (starRingEnd ℂ).injective.injOn, two_mul]
  apply add_le_add
  · refine Finset.sum_le_sum fun z h => Nat.cast_le.mpr ?_
    exact order_lower hF hd (fun j hj => (hv z h j hj).1)
  · refine Finset.sum_le_sum fun z h => Nat.cast_le.mpr ?_
    exact order_lower hF hd (fun j hj => (hv z h j hj).2)

end ZA02.Upper

namespace ZA02.Upper

open Real MeasureTheory Metric

/-- Only the part of the circle to the right of the central line contributes to growth. -/
noncomputable def rightPart (s : ℂ) : ℝ := max (s - 1 / 2).re 0

theorem rightPart_average {r : ℝ} (hr : 0 ≤ r) :
    circleAverage rightPart (1 / 2) r = r / π := by
  let g := fun t : ℝ => max (r * cos (t - π / 2)) 0
  have h (t : ℝ) : rightPart (circleMap (1 / 2) r (t + -(π / 2))) = g t := by
    unfold rightPart
    rw [circleMap_sub_center, circleMap_zero]
    simp [g, Complex.exp_re, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have hcont : Continuous g := by unfold g; fun_prop
  have hleft : (∫ t in (0 : ℝ)..π, g t) = r * 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..π, r * sin t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le pi_pos.le] at ht
        exact (congrArg (fun v : ℝ => max (r * v) 0) (cos_sub_pi_div_two t)).trans
          (max_eq_left (mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
        ring
  have hright : (∫ t in π..2 * π, g t) = 0 := by
    calc
      _ = ∫ _ in π..2 * π, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith [pi_pos] : π ≤ 2 * π)] at ht
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr
          (cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])))
      _ = _ := by simp
  rw [circleAverage_eq_integral_add (-(π / 2))]
  simp_rw [h]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (2 * π)),
    hleft, hright, add_zero, smul_eq_mul]
  field_simp

theorem rightPart_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ sphere (1 / 2 : ℂ) |r|) :
    rightPart z ≤ r := by
  rw [mem_sphere, dist_eq_norm, abs_of_nonneg hr] at hz
  exact max_le ((Complex.re_le_norm _).trans_eq hz) hr

theorem exp_tangent {u x a b Y : ℝ} (hu : 0 ≤ u) (hb : 0 < b) (hY : 0 < Y)
    (hlarge : u + 1 ≤ a * b * Y) :
    u * x + -a * exp (b * x) ≤ ((u + 1) * log Y) / b + -x := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (b * x - log Y))
    (show 0 ≤ u + 1 by linarith)
  have he := hh.trans (mul_le_mul_of_nonneg_right hlarge (exp_pos _).le)
  have heq : a * b * Y * exp (b * x - log Y) = a * b * exp (b * x) := by
    rw [exp_sub, exp_log hY]
    field_simp
  rw [heq] at he
  rw [← sub_le_iff_le_add, le_div_iff₀ hb]
  linarith only [he, hu]

theorem transform_bound {f : ℝ → ℝ} {C a b Y : ℝ} {z : ℂ}
    (hs : ∀ x, x < 0 → f x = 0) (hb : 0 < b) (hC : 1 ≤ C)
    (ht : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * exp (-a * exp (b * x)))
    (hY : 1 ≤ Y) (hlarge : rightPart z + 1 ≤ a * b * Y) :
    log ‖∫ x : ℝ, Complex.exp ((z - 1/2) * x) * f x‖ ≤
      (log C + log Y / b) + (log Y / b) * rightPart z := by
  let g := fun x : ℝ => Complex.exp ((z - 1/2) * x) * f x
  let B := ((rightPart z + 1) * log Y) / b
  have hp := zero_lt_one.trans_le hC
  have hu : 0 ≤ rightPart z := le_max_right _ _
  have point (x : ℝ) (hx : 0 ≤ x) : ‖g x‖ ≤ C * exp B * exp (-x) := by
    have h₁ : (z - 1 / 2).re * x ≤ rightPart z * x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hx
    have h₂ : (z - 1 / 2).re * x + -a * exp (b * x) ≤ B + -x :=
      (add_le_add_left h₁ _).trans (exp_tangent hu hb (zero_lt_one.trans_le hY) hlarge)
    have heq : ((z - 1 / 2) * (x : ℂ)).re = (z - 1 / 2).re * x := by
      simp [Complex.mul_re]
    unfold g
    rw [norm_mul, Complex.norm_exp, heq, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (ht x hx) (exp_pos _).le).trans
    rw [mul_left_comm _ C, ← exp_add, mul_assoc C, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) hp.le
  have he : ‖∫ x : ℝ, g x‖ ≤ C * exp B := by
    have hv : ∀ x ∉ Set.Ici (0 : ℝ), g x = 0 := by
      intro x hx
      simp [g, hs x (lt_of_not_ge hx)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv, integral_Ici_eq_integral_Ioi]
    calc
      _ ≤ ∫ x : ℝ in Set.Ioi 0, C * exp B * exp (-x) := by
        apply norm_integral_le_of_norm_le
          ((integrableOn_exp_neg_Ioi 0).const_mul (C * exp B))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact point x (le_of_lt hx)
      _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  change log ‖∫ x : ℝ, g x‖ ≤ _
  rcases (norm_nonneg (∫ x : ℝ, g x)).eq_or_lt with h | h
  · rw [← h, log_zero]
    exact add_nonneg (add_nonneg (log_nonneg hC) (div_nonneg (log_nonneg hY) hb.le))
      (mul_nonneg (div_nonneg (log_nonneg hY) hb.le) hu)
  · apply (log_le_log h he).trans
    rw [log_mul hp.ne' (exp_pos B).ne', log_exp]
    unfold B
    exact le_of_eq (by ring)

theorem affine_average (r P Q : ℝ) (hr : 0 ≤ r) :
    circleAverage (fun z => P + Q * rightPart z) (1 / 2) r = P + Q * (r / π) := by
  have hq : CircleIntegrable (fun z => Q * rightPart z) (1 / 2) r := by
    apply ContinuousOn.circleIntegrable'
    unfold rightPart
    fun_prop
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hq, circleAverage_const]
  change P + circleAverage (fun z => Q • rightPart z) (1 / 2) r = _
  rw [circleAverage_fun_smul, rightPart_average hr, smul_eq_mul]

theorem growth {f : ℝ → ℝ} {C a b : ℝ}
    (hs : ∀ x, x < 0 → f x = 0) (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C)
    (ht : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * exp (-a * exp (b * x)))
    (hF : ∀ z, AnalyticAt ℂ (fun s : ℂ => ∫ x : ℝ, Complex.exp ((s-1/2)*x) * f x) z) :
    ∃ K : ℝ, ∀ r : ℝ, 4 ≤ r →
      b * (π * circleAverage (fun z => log ‖∫ x : ℝ, Complex.exp ((z-1/2)*x) * f x‖)
        (1 / 2) r) ≤ r * log r + K * r := by
  let D := 1 + 2 / (a * b)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hDp := zero_lt_one.trans_le hD
  let K := π * (b * log C + log D) + π + log D
  refine ⟨K, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hrp := zero_lt_one.trans_le hr1
  have hY : 1 ≤ D * r := one_le_mul_of_one_le_of_one_le hD hr1
  have hbig : r + 1 ≤ a * b * (D * r) := by
    have he : a * b * D = a * b + 2 := by
      unfold D
      rw [mul_add, mul_one, mul_div_cancel₀ _ (mul_pos ha hb).ne']
    rw [← mul_assoc, he]
    linarith only [hr1, mul_pos (mul_pos ha hb) hrp]
  let P := log C + log (D * r) / b
  let Q := log (D * r) / b
  have hcg : CircleIntegrable (fun z => P + Q * rightPart z) (1 / 2) r := by
    apply ContinuousOn.circleIntegrable'
    unfold rightPart
    fun_prop
  have hfg : AnalyticOnNhd ℂ (fun s : ℂ => ∫ x : ℝ, Complex.exp ((s-1/2)*x) * f x)
      (sphere (1 / 2) |r|) := fun z _ => hF z
  have hmean := circleAverage_mono hfg.meromorphicOn.circleIntegrable_log_norm hcg
    (fun z hz => transform_bound hs hb hC ht hY
      ((add_le_add_left (rightPart_le hrp.le hz) 1).trans hbig))
  rw [affine_average _ _ _ hrp.le] at hmean
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean pi_pos.le) hb.le).trans
  have heq : b * (π * (P + Q * (r / π))) =
      π * (b * log C + log D) + π * log r + r * log D + r * log r := by
    unfold P Q
    rw [log_mul hDp.ne' hrp.ne']
    field_simp
    ring
  rw [heq]
  have hnn : 0 ≤ π * (b * log C + log D) :=
    mul_nonneg pi_pos.le (add_nonneg (mul_nonneg hb.le (log_nonneg hC)) (log_nonneg hD))
  unfold K
  linarith only [le_mul_of_one_le_right hnn hr1, mul_le_mul_of_nonneg_left
    (log_le_self hrp.le) pi_pos.le]

end ZA02.Upper

namespace ZA02
open Real MeasureTheory Upper
open scoped ComplexConjugate

theorem not_attainable : (
open MeasureTheory in
open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let attainable := fun b : ℝ => ∃ f : ℝ → ℝ,
  (∀ l : ℕ, ContDiff ℝ l f) ∧ prob f ∧ (∀ x, x < 0 → f x = 0) ∧ vanish f ∧
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
   ∀ x : ℝ, 0 ≤ x → f x ≤ C * Real.exp (-a * Real.exp (b*x))
(∀ b : ℝ, 1 < b → ¬ attainable b)) := by
  dsimp only
  rintro b hb ⟨f, hc, ⟨hn, _, hm⟩, hs, hv, C, a, hC, ha, ht⟩
  have hbp := zero_lt_one.trans hb
  let C' := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have ht' (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ C' * exp (-a * exp (b * x)) := by
    rw [abs_of_nonneg (hn x)]
    exact (ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  let F := fun z : ℂ => ∫ x : ℝ, Complex.exp ((z - 1/2) * x) * f x
  have hM := moment_analytic (hc 0).continuous hs ha hbp (zero_lt_one.trans_le hC') ht'
  have hF : ∀ z, AnalyticAt ℂ F z := fun z => (hM z).1
  have h0 : F (1 / 2) ≠ 0 := by
    simp [F, integral_complex_ofReal, hm]
  obtain ⟨K, hK⟩ := growth hs ha hbp hC' ht' hF
  let A := fun R : ℝ => π * circleAverage (fun z => log ‖F z‖) (1 / 2) R
  refine grid (A := A) (L := loss) hb hK ?_
  intro R c hr hc'
  obtain ⟨Z, hZ, hcount⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (R - 1) (by linarith)
  have hN := count_lower hr hcount
  rw [Nat.cast_sum] at hN
  have hz : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ R - 1 := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := (hZ z).mp hz
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hj : ∀ z ∈ Z, ∀ j < analyticOrderNatAt riemannZeta z,
      iteratedDeriv j F z = 0 ∧ iteratedDeriv j F (conj z) = 0 := by
    intro z hz j hj
    obtain ⟨h₁, h₂, _, _, h₅⟩ := (hZ z).mp hz
    have hzz : (∫ x : ℝ, (x : ℂ)^j * Complex.exp ((z - 1/2) * x) * f x) = 0 :=
      (hv z ⟨h₁, h₂, h₅⟩).2 j hj
    unfold F
    rw [(hM z).2 j, (hM (conj z)).2 j]
    refine ⟨hzz, ?_⟩
    have hh := congrArg (fun t : ℂ => conj t) hzz
    change conj (∫ x : ℝ, (x : ℂ)^j * Complex.exp ((z - 1/2) * x) * f x) = conj 0 at hh
    rw [← integral_conj] at hh
    simpa only [map_mul, map_pow, map_sub, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, ← Complex.exp_conj, map_zero] using hh
  have hpair := paired_jensen hF h0 (by linarith : 0 < R) hc' Z
    (analyticOrderNatAt riemannZeta) hz hj
  unfold A
  linarith only [mul_le_mul_of_nonneg_left hN (log_nonneg hc'.le),
    mul_le_mul_of_nonneg_left hpair pi_pos.le]

end ZA02
end

theorem Conjectures.TriangleLogSaving.Za02 : (open MeasureTheory in
open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let attainable := fun b : ℝ => ∃ f : ℝ → ℝ,
  (∀ l : ℕ, ContDiff ℝ l f) ∧ prob f ∧ (∀ x, x < 0 → f x = 0) ∧ vanish f ∧
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
   ∀ x : ℝ, 0 ≤ x → f x ≤ C * Real.exp (-a * Real.exp (b*x))
(∀ b : ℝ, 0 < b → b < 1 → attainable b) ∧
(∀ b : ℝ, 1 < b → ¬ attainable b)) := by
  exact ⟨ZA02.attainable_lower, ZA02.not_attainable⟩
