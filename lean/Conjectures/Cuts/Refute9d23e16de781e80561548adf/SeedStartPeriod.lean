import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodLift

open MeasureTheory intervalIntegral Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

variable {v : ℝ → ℝ}

theorem period_periodic (hr : Radius v 7) (he : ∀ x, v (-x) = v x) :
    Function.Periodic (period 1 v) 1 := by
  have hm : mirror v = v := funext he
  have hp := fullPeriod_periodic hr (by norm_num : (0:ℝ) < 1)
  unfold fullPeriod at hp
  rw [hm] at hp
  exact hp

theorem period_even (hr : Radius v 7) (he : ∀ x, v (-x) = v x) (x : ℝ) :
    period 1 v (-x) = period 1 v x := by
  rw [← (period_periodic hr he).sub_eq' (x := x)]
  unfold period
  rw [sub_sub_cancel, add_comm]

theorem ray_smooth (hr : Radius v 7) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (ray 1 v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (7-x)
  have hc : ContDiff ℝ ∞ (fun y : ℝ => ∑ n ∈ range N, v (y + n * 1)) := by
    apply ContDiff.sum
    intro n _
    exact hv.comp (contDiff_id.add contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show 7 - (N:ℝ) < x by linarith)] with y hy
  exact ray_cut hr (by norm_num : (0:ℝ) < 1) (by linarith : 7 < y + N * 1)

theorem period_smooth (hr : Radius v 7) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (period 1 v) :=
  (ray_smooth hr hv).add ((ray_smooth hr hv).comp (contDiff_const.sub contDiff_id))

theorem period_finite (hr : Radius v 7) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    period 1 v x = (∑ n ∈ range 8, v (x + n * 1)) + ∑ n ∈ range 8, v (1 - x + n * 1) := by
  have hh : (0:ℝ) < 1 := by norm_num
  rw [period, ray_cut hr hh (N := 8) (by norm_num; linarith [hx.1]),
    ray_cut hr hh (N := 8) (by norm_num; linarith [hx.2])]

theorem period_integral (hr : Radius v 7) (he : ∀ x, v (-x) = v x) (hv : Continuous v) :
    (∫ t in (0:ℝ)..1, period 1 v t) = ∫ t, v t := by
  let f := fun t : ℝ => ∑ n ∈ range 8, v (t + n * 1)
  have hc : Continuous f :=
    continuous_finsetSum _ (fun _ _ => hv.comp (continuous_id.add_const _))
  have hc' : Continuous (fun t => f (1-t)) := hc.comp (continuous_const.sub continuous_id)
  have hh : (0:ℝ) < 1 := by norm_num
  have ha : (∫ t in (0:ℝ)..1, period 1 v t) = (∫ t in (0:ℝ)..1, f t + f (1-t)) := by
    apply integral_congr
    rw [Set.uIcc_of_le hh.le]
    exact fun _ ht => period_finite hr ht
  rw [ha, intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    integral_comp_sub_left, sub_self, sub_zero]
  have hp := period_box hv hr he hh (1/2)
  rw [period, show (1:ℝ) - 1/2 = 1/2 by norm_num, ray_cut (hr.box hh) hh (N := 8) (by norm_num)] at hp
  have heq (n : ℕ) : box 1 v (1/2 + n * 1) = ∫ t in (0:ℝ)..1, v (t + n * 1) := by
    rw [integral_comp_add_right, box, div_one]
    ring_nf
  unfold f
  rw [intervalIntegral.integral_finsetSum (f := fun n : ℕ => fun t => v (t + n * 1))
    (fun _ _ => (hv.comp (continuous_id.add_const _)).intervalIntegrable _ _)]
  simpa only [heq, div_one] using hp

end
end P61.Base.Seed
