import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioReal

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

variable {B : Base} {v w g q : ℝ → ℝ} {H J A C D δ : ℝ}

theorem realGevrey.local_ratio (hv : realGevrey H v A) (hJ : H ≤ J)
    (hq : realGevrey J q C) (hg : ContDiff ℝ ∞ g)
    (hδ : 0 < δ) (hs : (H/J)*A ≤ δ/2) (hD : 0 ≤ D)
    (hl : ∀ x, |x| ≤ 2.51 → δ ≤ v x)
    (he : ∀ x, |x| ≤ 2.51 → (fun y => v y * g y) =ᶠ[𝓝 x] q)
    (ht : ∀ x, 2.51 < |x| → ∃ a, |a| ≤ D ∧ g =ᶠ[𝓝 x] fun _ => a) :
    realGevrey J g (D + 2*C/δ) := by
  have hg' := ofReal_smooth_iff.mpr hg
  refine ⟨hq.pos, hg', fun x n => ?_⟩
  rcases le_or_gt |x| 2.51 with hx|hx
  · apply le_trans _ (le_add_of_nonneg_left hD)
    apply ratio_sum_le hv hg' hq hJ hδ _ hs
    · filter_upwards [he x hx] with y hy
      simp only [← Complex.ofReal_mul, hy]
    · simpa using (hl x hx).trans (le_abs_self _)
  · obtain ⟨a, ha, heq⟩ := ht x hx
    have hu : (fun y => (g y : ℂ)) =ᶠ[𝓝 x] fun _ => (a:ℂ) := by
      filter_upwards [heq] with y hy
      rw [hy]
    have hb := gevrey.bound (realGevrey.constant hq.pos a) x n
    apply le_trans _ (hb.trans (ha.trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) hq.nonneg) hδ.le))))
    exact le_of_eq (sum_congr rfl fun i _ => by unfold gevreyTerm; rw [hu.iteratedDeriv_eq i])

def margin : ℝ := floorVal (bump 0.04)/2

theorem margin_pos : 0 < margin := half_pos bump_four.floor_pos

def ratioScale (H A : ℝ) : ℝ := H + 2*H*A/margin
def probCost (A : ℝ) : ℝ := 1 + 2*(6*A)/margin
def diffCost (A : ℝ) : ℝ := 2*(6+probCost A)/margin

theorem scale_spec (hH : 0 < H) (ha : 0 ≤ A) :
    H ≤ ratioScale H A ∧ (H/ratioScale H A)*A ≤ margin/2 := by
  have hm := margin_pos
  have hl : H ≤ ratioScale H A := by unfold ratioScale; exact le_add_of_nonneg_right (by positivity)
  refine ⟨hl, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (hH.trans_le hl)]
  unfold ratioScale
  field_simp
  nlinarith

structure RatioInput (B : Base) (v : ℝ → ℝ) (H A : ℝ) : Prop where
  prepared : Prepared B v
  lower : ∀ x, |x| ≤ 2.51 → margin ≤ v x
  size : realGevrey H v A

namespace RatioInput

variable (p : RatioInput B v H A)
include p

theorem middle (x : ℝ) (hx : |x| ≤ 2.51) :
    (fun y => v y * prob B v y) =ᶠ[𝓝 x] centralFlow B v := by
  have hp := (margin_pos.trans_le (p.lower x hx)).ne'
  have hu : ∀ᶠ y in 𝓝 x, |y| < 3 :=
    continuous_abs.continuousAt (Iio_mem_nhds (show |x| < 3 by linarith))
  filter_upwards [hu, p.prepared.smooth.continuous.continuousAt.eventually_ne hp] with y hy hn
  rw [prob, ite_eq_right hn, mul_div_cancel₀ _ hn, flow_central p.prepared.radius hy.le]

theorem exterior (x : ℝ) (hx : 2.51 < |x|) :
    prob B v =ᶠ[𝓝 x] fun _ => (if x < 0 then 0 else 1) := by
  rcases lt_or_ge x 0 with h|h
  · rw [abs_of_neg h] at hx
    filter_upwards [Iio_mem_nhds (show x < -2.51 by linarith)] with y hy
    rw [prob_left p.prepared.radius (le_of_lt hy), ite_eq_left h]
  · rw [abs_of_nonneg h] at hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [prob_right p.prepared.balance p.prepared.radius (le_of_lt hy), ite_eq_right h.not_gt]

theorem probability : realGevrey (ratioScale H A) (prob B v) (probCost A) := by
  obtain ⟨hJ, hs⟩ := scale_spec p.size.pos p.size.nonneg
  exact realGevrey.local_ratio p.size hJ
    (gevrey.mono_parameter (realGevrey.central p.size B) hJ) (p.prepared.probSmooth true)
    margin_pos hs (by norm_num) p.lower p.middle
    (fun x hx => ⟨_, by split <;> norm_num, p.exterior x hx⟩)

theorem probability_diff (r : RatioInput B w H A) (hd : realGevrey H (v-w) D) :
    realGevrey (ratioScale H A) (prob B v - prob B w) (diffCost A * D) := by
  obtain ⟨hJ, hs⟩ := scale_spec p.size.pos p.size.nonneg
  have hd' : realGevrey (ratioScale H A) (v-w) D := gevrey.mono_parameter hd hJ
  have hq := realGevrey.minus (realGevrey.central hd' B)
    (realGevrey.times hd' r.probability)
  have hc : ContDiff ℝ ∞ (prob B v - prob B w) :=
    (realGevrey.smooth p.probability).sub (realGevrey.smooth r.probability)
  have he (x : ℝ) (hx : |x| ≤ 2.51) :
      (fun y => v y * (prob B v - prob B w) y) =ᶠ[𝓝 x]
        centralFlow B (v-w) - (v-w)*prob B w := by
    filter_upwards [p.middle x hx, r.middle x hx] with y hy hz
    rw [centralFlow_sub]
    simp only [Pi.sub_apply, Pi.mul_apply, ← hy, ← hz]
    ring
  have ht (x : ℝ) (hx : 2.51 < |x|) :
      ∃ a, |a| ≤ (0:ℝ) ∧ (prob B v - prob B w) =ᶠ[𝓝 x] fun _ => a := by
    refine ⟨0, by simp, ?_⟩
    filter_upwards [p.exterior x hx, r.exterior x hx] with y hy hz
    rw [Pi.sub_apply, hy, hz, sub_self]
  have hb := realGevrey.local_ratio p.size hJ hq hc margin_pos hs le_rfl p.lower he ht
  apply gevrey.mono hb
  unfold diffCost
  exact le_of_eq (by ring)

end RatioInput

end
end P61.Base.Seed
