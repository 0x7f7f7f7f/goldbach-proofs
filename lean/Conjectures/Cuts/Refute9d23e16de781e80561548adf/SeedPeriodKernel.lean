import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodSmooth

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

variable {B : Base} {v ψ u : ℝ → ℝ}

def centralFlow (B : Base) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  B.q * (∑ n ∈ range 3, v (c B - B.q * x + n * d B)) -
    ∑ n ∈ range 3, v (s B - x + n * s B)

theorem flow_central (hr : Radius v (outer B)) {x : ℝ} (hx : |x| ≤ 3) :
    flow B v x = centralFlow B v x := by
  have h₁ : outer B < c B - B.q * x + (↑(3 : ℕ) : ℝ) * d B := by
    unfold c
    norm_num
    nlinarith [B.hq₂, B.q_pos, (abs_le.mp hx).2, (d_range B).1, outer_max B]
  have h₂ : outer B < s B - x + (↑(3 : ℕ) : ℝ) * s B := by
    norm_num
    linarith [(abs_le.mp hx).2, (s_range B).1, outer_max B]
  rw [flow, ray_cut hr (d_pos B) h₁, ray_cut hr (s_pos B) h₂]
  rfl

theorem centralFlow_smooth (B : Base) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (centralFlow B v) := by
  unfold centralFlow
  apply ContDiff.sub
  · apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro n _
    exact hv.comp ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add contDiff_const)
  · apply ContDiff.sum
    intro n _
    exact hv.comp ((contDiff_const.sub contDiff_id).add contDiff_const)

theorem negative_end (hr : Radius v (outer B)) {x : ℝ} (hx : 2.51 ≤ x) :
    flow B v (-x) = 0 := by
  have hd : outer B < c B - B.q * (-x) + (↑(0 : ℕ) : ℝ) * d B := by
    simpa using beyond B hx
  have hs : outer B < s B - (-x) + (↑(0 : ℕ) : ℝ) * s B := by
    norm_num
    linarith [(s_range B).1, outer_max B]
  rw [flow, ray_cut hr (d_pos B) hd, ray_cut hr (s_pos B) hs]
  simp

theorem prob_left (hr : Radius v (outer B)) {x : ℝ} (hx : x ≤ -2.51) :
    prob B v x = 0 := by
  have hf : flow B v x = 0 := by
    simpa using negative_end hr (x := -x) (by linarith)
  simp [prob, hf, show x < 0 by linarith]

theorem prob_right (b : Balance B v) (hr : Radius v (outer B)) {x : ℝ} (hx : 2.51 ≤ x) :
    prob B v x = 1 := by
  have hf := b.split x
  rw [negative_end hr hx, add_zero] at hf
  unfold prob
  split_ifs with h hx'
  · linarith
  · rfl
  · rw [hf, div_self h]

theorem prob_reflect (b : Balance B v) (h : v 0 ≠ 0) (x : ℝ) :
    prob B v (-x) = 1 - prob B v x := by
  unfold prob
  rw [b.even]
  by_cases hx : v x = 0
  · have hn : x ≠ 0 := by rintro rfl; exact h hx
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [hx, hl, show ¬ -x < 0 by linarith]
    · simp [hx, hl.not_gt, neg_lt_zero.mpr hl]
  rw [ite_eq_right hx, ite_eq_right hx, eq_sub_iff_add_eq, ← add_div, add_comm, b.split, div_self hx]

theorem prob_smooth (b : Balance B v) (hr : Radius v (outer B)) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x, |x| ≤ 2.51 → 0 < v x) : ContDiff ℝ ∞ (prob B v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : |x| ≤ 2.51
  · have hx := (hp x h).ne'
    have hs := (centralFlow_smooth B hv).contDiffAt.div hv.contDiffAt hx
    apply hs.congr_of_eventuallyEq
    have ha : ∀ᶠ y in 𝓝 x, |y| < 3 :=
      (continuous_abs.continuousAt (Iio_mem_nhds (show |x| < 3 by linarith)))
    filter_upwards [ha, hv.continuous.continuousAt.eventually_ne hx] with y hy hne
    rw [prob, ite_eq_right hne, flow_central hr hy.le]
    rfl
  · rw [abs_le, not_and_or, not_le, not_le] at h
    rcases h with h|h
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact prob_left hr (le_of_lt hy)
    · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact prob_right b hr (le_of_lt hy)

theorem kernel_smooth (b : Balance B v) (hr : Radius v (outer B)) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x, |x| ≤ 2.51 → 0 < v x) (a : Bool) : ContDiff ℝ ∞ (kernel B v a) := by
  cases a
  · exact contDiff_const.sub (prob_smooth b hr hv hp)
  · exact prob_smooth b hr hv hp

theorem unperturbed_smooth (B : Base) (a : Bool) :
    ContDiff ℝ ∞ (kernel B (seed B (bump 0.04)) a) :=
  kernel_smooth (bump_four.balance B) (bump_four.three B).radius (seed_smooth B)
    (fun _ hx => bump_four.floor_pos.trans_le (bump_four.uniform B (hx.trans (inner_min B)))) a

theorem perturbed_smooth (p : Perturb B (bump 0.04) u) (hu : ContDiff ℝ ∞ u) (a : Bool) :
    ContDiff ℝ ∞ (kernel B (seed B (bump 0.04) + u) a) :=
  kernel_smooth (Perturb.balance bump_four p) (Perturb.bound bump_four p)
    ((seed_smooth B).add hu) (fun _ hx =>
      (half_pos bump_four.floor_pos).trans_le (Perturb.lower bump_four p (hx.trans (inner_min B)))) a

end
end P61.Base.Seed
