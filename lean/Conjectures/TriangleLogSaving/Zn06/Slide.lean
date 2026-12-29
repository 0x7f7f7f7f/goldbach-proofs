import Conjectures.TriangleLogSaving.Zn06.Extract
import Conjectures.TriangleLogSaving.Ze02.Vertical.Shift

/- We apply the ZE02 vertical shift under a Gaussian and average over
   the Gaussian's center. Absolute convergence on the two boundary lines
   suffices to remove the Gaussian. -/
noncomputable section
open MeasureTheory GridStability
open scoped Real
open private GridStability.gaussian_bound from Conjectures.TriangleLogSaving.Ze02.Vertical.Shift

namespace OneSide

private lemma normal {A : ℝ} (hA : 0 < A) (s : ℂ) :
    (∫ h : ℝ, gaussian A h s) = ((π:ℂ) / A) ^ (1/2:ℂ) := by
  let v := s - 1/2
  let c := -2 * (A : ℂ) * v * Complex.I
  let d := (A:ℂ) * v^2
  have he (h : ℝ) : gaussian A h s =
      Complex.exp (-(A:ℂ)*h^2 + c*h + d) := by
    unfold gaussian c d v
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hc : c^2 = -(-2*(A:ℂ)*v)^2 := by rw [show c = _ from rfl,mul_pow,Complex.I_sq,mul_neg_one]
  have hd : d - c^2/(4 * -(A:ℂ)) = 0 := by
    rw [hc]
    unfold d
    have hn := Complex.ofReal_ne_zero.mpr hA.ne'
    field_simp
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic (by simpa using hA : (-(A:ℂ)).re < 0),
    hd, neg_neg, Complex.exp_zero, mul_one]

private lemma average {A : ℝ} (hA : 0 < A) {F : ℂ → ℂ} {a : ℝ}
    (hc : Continuous (fun t => F (vertical a t)))
    (hi : Integrable (fun t => F (vertical a t))) :
    (∫ h : ℝ, ∫ t : ℝ, gaussian A h (vertical a t) * F (vertical a t)) =
      ((π:ℂ) / A) ^ (1/2:ℂ) * (∫ t : ℝ, F (vertical a t)) := by
  let f (t h : ℝ) := gaussian A h (vertical a t) * F (vertical a t)
  let C := Real.exp (A*(a-1/2)^2)
  have he (t h : ℝ) : ‖f t h‖ = C * Real.exp (-A*(h-t)^2) * ‖F (vertical a t)‖ := by
    rw [show f t h = _ from rfl, norm_mul, gaussian, Complex.norm_exp, ← Real.exp_add]
    congr 2
    simp [vertical, sq, Complex.mul_re, Complex.mul_im]
    ring
  have hf (t : ℝ) : Integrable (fun h => ‖f t h‖) := by
    simp_rw [he]
    exact (((integrable_exp_neg_mul_sq hA).comp_sub_right t).const_mul _).mul_const _
  have hm : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    apply Continuous.mul _ (hc.comp continuous_fst)
    unfold gaussian vertical
    fun_prop
  have hp : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun t => (integrable_norm_iff (f := f t)
        (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mp (hf t)
    · change Integrable (fun t : ℝ => ∫ h, ‖f t h‖)
      simp_rw [he, integral_mul_const, integral_const_mul,
        integral_sub_right_eq_self (fun h => Real.exp (-A*h^2))]
      exact hi.norm.const_mul _
  rw [← integral_integral_swap hp]
  simp_rw [f, integral_mul_const, normal hA, integral_const_mul]

set_option maxHeartbeats 800000 in
lemma slide {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F band)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖F s‖ ≤ Real.exp (B*(1+s.im^2)))
    (hr : Integrable (fun t => F (point (5/4) t)))
    (hl : Integrable (fun t => F (point (-1/4) t))) :
    (∫ t : ℝ, F (point (5/4) t)) = ∫ t : ℝ, F (point (-1/4) t) := by
  let A := 2*(B+1)
  have hA : 0 < A := by unfold A; positivity
  have hc (a : ℝ) (hx : |a-1/2| < 1) : Continuous (fun t => F (vertical a t)) :=
    ha.continuousOn.comp_continuous (by unfold vertical; fun_prop) fun t =>
      by simpa [vertical,band] using hx
  have he (h : ℝ) :
      (∫ t : ℝ, gaussian A h (vertical (5/4) t) * F (vertical (5/4) t)) =
      (∫ t : ℝ, gaussian A h (vertical (-1/4) t) * F (vertical (-1/4) t)) := by
    have hg : Differentiable ℂ (gaussian A h) := by unfold gaussian; fun_prop
    have hga : AnalyticOnNhd ℂ (gaussian A h) band := fun z _ => hg.analyticAt z
    have hshift := vertical_shift (hga.mul ha)
      (C := Real.exp (2*(B+1)*(1+h^2)+B)) (fun s hs => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb _ hs) (norm_nonneg _)).trans (GridStability.gaussian_bound hB h s hs))
    exact hshift
  apply mul_left_cancel₀ (show ((π:ℂ) / A) ^ (1/2:ℂ) ≠ 0 by simp [Real.pi_ne_zero,hA.ne'])
  unfold point
  change ((π:ℂ) / A) ^ (1/2:ℂ) * (∫ t, F (vertical (5/4) t)) =
    ((π:ℂ) / A) ^ (1/2:ℂ) * (∫ t, F (vertical (-1/4) t))
  rw [← average hA (hc (5/4) (by norm_num)) hr,
      ← average hA (hc (-1/4) (by norm_num)) hl]
  simp_rw [he]

end OneSide
