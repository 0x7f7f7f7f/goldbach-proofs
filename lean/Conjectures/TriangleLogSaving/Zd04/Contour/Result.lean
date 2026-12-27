import Conjectures.TriangleLogSaving.Zd04.Arc
import Conjectures.TriangleLogSaving.Zd04.Contour.Lift

noncomputable section
open Set Metric Complex Filter MeasureTheory ZetaWindow
open scoped Topology

namespace HalfLog

namespace Contour

private lemma lifted_im {t y : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hy : 0 < y) :
    0 < (arc t + I * y).im := by
  rw [add_im, I_mul_im, ofReal_re, arc_im]
  exact add_pos_of_nonneg_of_pos (div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)) hy

private lemma lifted_cont {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun t => speed t * g (arc t + I * y)) (Icc (-1 : ℝ) 1) := by
  intro t ht
  have h := (hd _ (lifted_im ht hy)).continuousAt
  exact (speed_cont.continuousAt.mul
    (h.comp (f := fun s => arc s + I * y) (x := t)
      (arc_cont.add continuous_const).continuousAt)).continuousWithinAt

/-- Moving the whole arc up preserves its endpoints relative to the chord.
Both integrals are differences of the same primitive. -/
theorem lifted_eq {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ in Ioo (-1 : ℝ) 1, speed t * g (arc t + I * y)) =
      ∫ x : ℝ in (-1 : ℝ)..1, g (x + I * y) := by
  obtain ⟨P, hP⟩ := lifted_primitive hd hy
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hleft : arc (-1) = -1 := by
    apply Complex.ext <;> norm_num [arc_re, arc_im]
  have hright : arc 1 = 1 := by
    apply Complex.ext <;> norm_num [arc_re, arc_im]
  have harc : (∫ t : ℝ in (-1 : ℝ)..1, speed t * g (arc t + I * y)) =
      P (arc 1) - P (arc (-1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P ∘ arc) ?_
      ((lifted_cont hd hy).intervalIntegrable_of_Icc hab)
    rw [uIcc_of_le hab]
    intro t ht
    have him : 0 ≤ (arc t).im := by
      rw [arc_im]
      exact div_nonneg (by nlinarith [ht.1, ht.2]) (by positivity)
    exact (hP _ (arc_norm t).le him).scomp t (arc_deriv t)
  have hline : (∫ x : ℝ in (-1 : ℝ)..1, g (x + I * y)) =
      P ((1 : ℝ) : ℂ) - P (((-1 : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => P x) ?_ ?_
    · rw [uIcc_of_le hab]
      intro x hx
      have hx' : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact hx
      exact (hP _ hx' (by simp)).comp_ofReal
    · apply Continuous.intervalIntegrable
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have him : 0 < ((x : ℂ) + I * y).im := by simpa using hy
      exact (hd _ him).continuousAt.comp (f := fun u : ℝ => (u : ℂ) + I * y) (x := x)
        (continuous_ofReal.add continuous_const).continuousAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, harc,
    hleft, hright, hline, ofReal_neg, ofReal_one]

/-- The translated arcs stay in the same two cones at low heights. The part
above height one lies in a fixed compact subset of the upper half-plane. -/
private lemma lifted_bound {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hc : cusp g) :
    ∃ B : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖speed t * g (arc t + I * y)‖ ≤ B := by
  let K := closedBall (0 : ℂ) 2 ∩ {z : ℂ | 1 ≤ z.im}
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hg : ContinuousOn g K := by
    intro z hz
    have hz' : 1 ≤ z.im := hz.2
    exact (hd z (zero_lt_one.trans_le hz')).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn hg
  obtain ⟨C, _, hC⟩ := hc 0
  refine ⟨2 * max C D, ?_⟩
  intro y hy t ht
  rw [norm_mul]
  apply mul_le_mul (speed_bound t) _ (norm_nonneg _) (by norm_num)
  rcases le_total (arc t + I * y).im 1 with hlo | hhi
  · have hcone : |(arc t + I * y).re - 1| ≤ (arc t + I * y).im ∨
        |(arc t + I * y).re + 1| ≤ (arc t + I * y).im := by
      simp only [add_re, I_mul_re, ofReal_im, neg_zero, add_zero, add_im, I_mul_im, ofReal_re]
      exact (arc_cone ht).imp (fun h => h.trans (le_add_of_nonneg_right hy.1.le))
        (fun h => h.trans (le_add_of_nonneg_right hy.1.le))
    have h := hC _ (lifted_im (Ioo_subset_Icc_self ht) hy.1) hlo hcone
    rw [pow_zero, mul_one] at h
    exact h.trans (le_max_left _ _)
  · refine (hD _ ⟨?_, hhi⟩).trans (le_max_right _ _)
    rw [mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [arc_norm, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]
    linarith [hy.2]

theorem lifted_tendsto {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hc : cusp g) :
    Tendsto (fun y : ℝ => ∫ t : ℝ in Ioo (-1 : ℝ) 1, speed t * g (arc t + I * y))
      (𝓝[>] 0) (𝓝 (arcInt g)) := by
  obtain ⟨B, hB⟩ := lifted_bound hd hc
  unfold arcInt weight
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact ((lifted_cont hd hy).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hB y hy t ht
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hh : ContinuousAt (fun y : ℝ => speed t * g (arc t + I * y)) 0 := by
      have him : 0 < (arc t + I * ((0 : ℝ) : ℂ)).im := by simpa using arc_pos ht
      exact continuousAt_const.mul ((hd _ him).continuousAt.comp
        (f := fun y : ℝ => arc t + I * y) (x := 0)
        (continuous_const.add (continuous_const.mul continuous_ofReal)).continuousAt)
    simpa only [ofReal_zero, mul_zero, add_zero] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))

end Contour

/-- A two-periodic holomorphic function with the prescribed cusp bounds has
the same integral along the upper semicircle as along any lifted period. -/
theorem arcInt_horizontal {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → g (2 + z) = g z) (hc : cusp g)
    {Y : ℝ} (hY : 0 < Y) :
    arcInt g = ∫ x : ℝ in (-1 : ℝ)..1, g (x + Complex.I * Y) := by
  apply tendsto_nhds_unique (Contour.lifted_tendsto hd hc)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact ((Contour.lifted_eq hd hy).trans (Contour.horizontal_eq hd hp hy hY)).symm

end HalfLog
