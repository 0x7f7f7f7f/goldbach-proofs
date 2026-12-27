import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

variable {B : Base} {v w f : ℝ → ℝ} {n : ℕ} {A : ℝ}

private theorem ray_deriv_le (hr : Radius f 3) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, |iteratedDeriv n f y| ≤ A) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv n (ray 1 f) x| ≤ 4*A := by
  have he : ray 1 f =ᶠ[𝓝 x] fun z => ∑ k ∈ range 4, f (z + k * 1) := by
    filter_upwards [lt_mem_nhds (show -1 < x by linarith)] with z hz
    exact ray_cut hr (by norm_num : (0:ℝ) < 1) (N := 4) (by norm_num; linarith)
  have hc (k : ℕ) : ContDiff ℝ ∞ (fun z => f (z + k * 1)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [he.iteratedDeriv_eq n,
    iteratedDeriv_fun_sum (f := fun k : ℕ => fun z => f (z + k * 1))
      (fun k _ => (hc k).contDiffAt.of_le (by simp))]
  simp only [iteratedDeriv_comp_add_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_card_nsmul _ _ A (fun k _ => h _)).trans (by simp [nsmul_eq_mul])

theorem period_deriv_le (hr : Radius f 3) (he : ∀ x, f (-x) = f x)
    (hf : ContDiff ℝ ∞ f) (h : ∀ y, |iteratedDeriv n f y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (period 1 f) x| ≤ 8*A := by
  have hs : Radius f 7 := hr.mono (by norm_num)
  have hh := period_periodic hs he
  have hz : (fun y => period 1 f (y - (⌊x⌋:ℝ))) = period 1 f := by
    funext y
    simpa using (hh.int_mul ⌊x⌋).sub_eq y
  have hz' := congrArg (fun g => iteratedDeriv n g x) hz
  have heq : iteratedDeriv n (period 1 f) (Int.fract x) =
      iteratedDeriv n (period 1 f) x := by
    simpa only [iteratedDeriv_comp_sub_const, Int.fract] using hz'
  have hc := ray_smooth hs hf
  have hc' : ContDiff ℝ ∞ (fun y => ray 1 f (1-y)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  rw [← heq]
  unfold period
  rw [iteratedDeriv_fun_add (hc.contDiffAt.of_le (by simp))
    (hc'.contDiffAt.of_le (by simp)), iteratedDeriv_comp_const_sub]
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith [ray_deriv_le hr hf h (Int.fract_nonneg x),
    ray_deriv_le hr hf h (sub_nonneg.mpr (Int.fract_lt_one x).le)]

theorem move_smooth (B : Base) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (move B f) :=
  (hf.comp (contDiff_id.sub contDiff_const)).sub hf

theorem drift_smooth (B : Base) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (drift B f) :=
  (move_smooth B hf).add ((move_smooth B hf).comp contDiff_id.neg)

theorem move_deriv_le (B : Base) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (move B f) x| ≤ A * B.α⁻¹ := by
  have hc : ContDiff ℝ ∞ (fun y => f (y - B.α⁻¹)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  unfold move
  rw [iteratedDeriv_fun_sub (hc.contDiffAt.of_le (by simp))
    (hf.contDiffAt.of_le (by simp)), iteratedDeriv_comp_sub_const]
  have hb (y : ℝ) : ‖deriv (iteratedDeriv n f) y‖ ≤ A := by
    simpa only [Real.norm_eq_abs, iteratedDeriv_succ] using h y
  have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (contDiff_infty.mp hf (n+1)).differentiable_iteratedDeriv n
      (Nat.cast_lt.mpr n.lt_succ_self) y)
    (fun y _ => hb y) (Set.mem_univ x) (Set.mem_univ (x - B.α⁻¹))
  simpa only [Real.norm_eq_abs, sub_right_comm x B.α⁻¹ x, sub_self, zero_sub, abs_neg,
    abs_of_pos B.r_pos] using hm

theorem drift_deriv_le (B : Base) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (drift B f) x| ≤ 2 * A * B.α⁻¹ := by
  have hc := move_smooth B hf
  have hc' : ContDiff ℝ ∞ (fun y => move B f (-y)) := hc.comp contDiff_id.neg
  unfold drift
  rw [iteratedDeriv_fun_add (hc.contDiffAt.of_le (by simp))
    (hc'.contDiffAt.of_le (by simp)), iteratedDeriv_comp_neg]
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith [move_deriv_le B hf h x, move_deriv_le B hf h (-x)]

theorem drift_period_bound (B : Base) (hr : Radius (drift B f) 3) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (period 1 (drift B f)) x| ≤ 16 * A * B.α⁻¹ := by
  apply (period_deriv_le hr (drift_even B f) (drift_smooth B hf) (drift_deriv_le B hf h) x).trans
  exact le_of_eq (by ring)

theorem gStar_deriv_le (B : Base)
    (h : ∀ y, |iteratedDeriv (n+1) (pair B (seed B (bump 0.04)) false true) y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (gStar B) x| ≤ 16 * A * B.α⁻¹ := by
  rw [gStar_eq]
  exact drift_period_bound B (prepared_seed B).drift_radius
    ((prepared_seed B).pair_smooth _ _) h x

theorem Prepared.defect_deriv_le (p : Prepared B v) (q : Prepared B w)
    (h : ∀ y, |iteratedDeriv (n+1) (pair B v false true - pair B w false true) y| ≤ A) (x : ℝ) :
    |iteratedDeriv n (defect B v - defect B w) x| ≤ 16 * A * B.α⁻¹ := by
  rw [p.defect_sub q]
  have hc : ContDiff ℝ ∞ (pair B v false true - pair B w false true) :=
    (p.pair_smooth _ _).sub (q.pair_smooth _ _)
  apply drift_period_bound B _ hc h
  rw [drift_sub]
  exact p.drift_radius.sub q.drift_radius

end
end P61.Base.Seed
