import Conjectures.TriangleLogSaving.Za01.Sector.Bounds

/- A maximum principle with a varying angle, using two successive damping limits. -/
noncomputable section
open Set Filter Topology
namespace ZetaWindow.Sector

private theorem truncated {F : ℂ → ℂ} {A C δ ε t : ℝ}
    (hdiff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ F z)
    (ha : 0 < A) (hc : 1 ≤ C) (ht : 0 < t) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ∀ z : ℂ, 0 ≤ z.re → 4 ≤ ‖z‖ → ‖F z‖ ≤ Real.exp (A*‖z‖*Real.log ‖z‖))
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ δ*‖z‖ → ‖F z‖ ≤ C * Real.exp (ε*z.re))
    {z : ℂ} (hz : δ*‖z‖ < z.re) :
    ‖damp δ ε t F z‖ ≤ C := by
  let R := max (‖z‖+1) (max 4 (Real.exp (2*A/(t*δ))))
  let U := {w : ℂ | δ*‖w‖ < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have hu : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U :=
    ⟨hz, (lt_add_one ‖z‖).trans_le (le_max_left _ _)⟩
  have hcl : closure U ⊆ {w : ℂ | δ*‖w‖ ≤ w.re} :=
    closure_minimal (fun w (h : w ∈ U) => show δ*‖w‖ ≤ w.re from le_of_lt h.1)
      (isClosed_le (by fun_prop) (by fun_prop))
  have hbounded : Bornology.IsBounded U :=
    (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr
      ⟨R, fun _ h => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.2.le)⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbounded
    (DifferentiableOn.diffContOnCl ?_) ?_ (subset_closure hzU)
  · intro w hw
    have hw0 : 0 ≤ w.re := le_trans (by positivity) (show δ*‖w‖ ≤ w.re from hcl hw)
    exact (damp_diff δ ε t hw0 (hdiff w hw0)).differentiableWithinAt
  · intro w hw
    rw [hu.frontier_eq] at hw
    have hsec : δ*‖w‖ ≤ w.re := hcl hw.1
    have hw0 : 0 ≤ w.re := le_trans (by positivity) hsec
    by_cases h : w.re ≤ δ*‖w‖
    · exact damp_side (by linarith) ht hd hd' hsec (hb w hw0 h)
    · have hr : R ≤ ‖w‖ := le_of_not_gt fun hwr => hw.2 ⟨not_le.mp h, hwr⟩
      have hr₀ := (max_le_iff.mp (max_le_iff.mp hr).2)
      exact (damp_outer ha ht he hd hd' hsec hr₀.1 hr₀.2 (hg w hw0 hr₀.1)).trans hc

private theorem close_angle {F : ℂ → ℂ} {A C δ ε : ℝ}
    (hdiff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ F z)
    (ha : 0 < A) (hc : 1 ≤ C) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ∀ z : ℂ, 0 ≤ z.re → 4 ≤ ‖z‖ → ‖F z‖ ≤ Real.exp (A*‖z‖*Real.log ‖z‖))
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ δ*‖z‖ → ‖F z‖ ≤ C * Real.exp (ε*z.re))
    {z : ℂ} (hz : 0 ≤ z.re) : ‖F z‖ ≤ C * Real.exp (ε*z.re) := by
  by_cases hn : z.re ≤ δ*‖z‖
  · exact hb z hz hn
  have lim : Tendsto (fun t : ℝ => ‖damp δ ε t F z‖) (𝓝[>] 0)
      (𝓝 (‖F z‖ * Real.exp (-(ε*z.re)))) := by
    simp_rw [norm_damp]
    refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp
  have h : ‖F z‖ * Real.exp (-(ε*z.re)) ≤ C := by
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact truncated hdiff ha hc ht he hd hd' hg hb (not_le.mp hn)
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h

theorem bounded {F : ℂ → ℂ} {A C : ℝ}
    (hdiff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ F z)
    (ha : 0 < A) (hc : 1 ≤ C)
    (hg : ∀ z : ℂ, 0 ≤ z.re → 4 ≤ ‖z‖ → ‖F z‖ ≤ Real.exp (A*‖z‖*Real.log ‖z‖))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ δ*‖z‖ → ‖F z‖ ≤ C * Real.exp (ε*z.re))
    {z : ℂ} (hz : 0 ≤ z.re) : ‖F z‖ ≤ C := by
  have lim : Tendsto (fun ε : ℝ => C * Real.exp (ε*z.re)) (𝓝[>] 0) (𝓝 C) := by
    refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨δ, hd, hd', h⟩ := hb ε he
  exact close_angle hdiff ha hc he hd hd' hg h hz

end ZetaWindow.Sector
