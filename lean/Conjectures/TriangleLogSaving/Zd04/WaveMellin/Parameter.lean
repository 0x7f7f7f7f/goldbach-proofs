import Conjectures.TriangleLogSaving.Zd04.Basic

noncomputable section
open MeasureTheory Filter Set Metric ZetaWindow
open scoped Topology
namespace HalfLog.WaveMellin

/- A single local majorant suffices for holomorphy under the integral.
   Cauchy's estimate applies on discs contained in the larger ball. -/
theorem diff_integral {μ : Measure ℝ} {F : ℂ → ℝ → ℂ} {z : ℂ} {r : ℝ} {M : ℝ → ℝ}
    (hr : 0 < r) (hm : Integrable M μ)
    (hmeas : ∀ w ∈ ball z (2 * r), AEStronglyMeasurable (F w) μ)
    (hlocal : ∀ᵐ x ∂μ, ∀ w ∈ ball z (2 * r),
      DifferentiableAt ℂ (fun v => F v x) w ∧ ‖F w x‖ ≤ M x) :
    DifferentiableAt ℂ (fun v => ∫ x, F v x ∂μ) z := by
  have hz := mem_ball_self (show 0 < 2 * r by positivity) (x := z)
  have hF : Integrable (F z) μ :=
    hm.mono' (hmeas z hz) (hlocal.mono fun _ h => (h z hz).2)
  let D := fun w : ℂ => fun x : ℝ => deriv (fun v => F v x) w
  have hD : AEStronglyMeasurable (D z) μ := by
    classical
    let Q := fun w : ℂ => fun x : ℝ =>
      if w ∈ ball z (2 * r) then (w - z)⁻¹ • (F w x - F z x) else (0 : ℂ)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := Q) ?_ ?_
    · intro w
      by_cases hw : w ∈ ball z (2 * r)
      · simp only [Q, ite_eq_left hw]
        exact ((hmeas w hw).sub (hmeas z hz)).const_smul ((w-z)⁻¹)
      · simp only [Q, ite_eq_right hw]
        exact aestronglyMeasurable_const
    · filter_upwards [hlocal] with x hx
      apply (hx z hz).1.hasDerivAt.tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds z (show 0 < 2 * r by positivity))] with w hw
      simp only [Q, ite_eq_left hw, slope, vsub_eq_sub]
  have hb : ∀ w ∈ ball z r, closedBall w r ⊆ ball z (2 * r) := by
    intro w hw v hv
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    linarith [dist_triangle v w z]
  have hsmall := ball_subset_ball (show r ≤ 2 * r by linarith) (x := z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ball_mem_nhds z hr) (eventually_of_mem (ball_mem_nhds z (by positivity : 0 < 2 * r)) hmeas)
    hF hD ?_ (hm.div_const r) ?_).2.differentiableAt
  · filter_upwards [hlocal] with x hx
    have hd : DifferentiableOn ℂ (fun v => F v x) (ball z (2 * r)) :=
      fun w hw => (hx w hw).1.differentiableWithinAt
    intro w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd.diffContOnCl_ball (hb w hw)) (fun v hv => (hx v (hb w hw (sphere_subset_closedBall hv))).2)
  · filter_upwards [hlocal] with x hx
    exact fun w hw => (hx w (hsmall hw)).1.hasDerivAt

end HalfLog.WaveMellin
