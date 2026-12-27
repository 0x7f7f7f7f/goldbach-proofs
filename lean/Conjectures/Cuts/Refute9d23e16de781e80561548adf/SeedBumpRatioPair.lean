import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioProb

open MeasureTheory

namespace P61.Base.Seed
noncomputable section

def pairCost (A : ℝ) : ℝ := A * probCost A * probCost A

def pairDiffCost (A : ℝ) : ℝ := probCost A ^ 2 + 2 * A * probCost A * diffCost A

def seedCost : ℝ := (4 / ∫ t, raw 0.04 t) + 1

variable {B : Base} {v w u : ℝ → ℝ} {H A D : ℝ}

namespace RatioInput

variable (p : RatioInput B v H A)
include p

theorem branch (a : Bool) :
    realGevrey (ratioScale H A) (kernel B v a) (probCost A) := by
  cases a with
  | true => exact p.probability
  | false =>
    have he : kernel B v false = fun x => prob B v (-1*x+0) := by
      funext x
      simp only [neg_one_mul, add_zero]
      exact (p.prepared.kernel_neg true x).symm
    rw [he]
    exact realGevrey.rescale p.probability (by norm_num)

theorem branch_diff (r : RatioInput B w H A) (hd : realGevrey H (v-w) D) (a : Bool) :
    realGevrey (ratioScale H A) (kernel B v a - kernel B w a) (diffCost A * D) := by
  cases a with
  | true => exact p.probability_diff r hd
  | false =>
    have he : kernel B v false - kernel B w false =
        fun x => (prob B v - prob B w) (-1*x+0) := by
      funext x
      simp only [neg_one_mul, add_zero, Pi.sub_apply]
      exact congrArg₂ (· - ·) (p.prepared.kernel_neg true x).symm (r.prepared.kernel_neg true x).symm
    rw [he]
    exact realGevrey.rescale (p.probability_diff r hd) (by norm_num)

theorem pair_bound (a b : Bool) :
    realGevrey (ratioScale H A) (pair B v a b) (pairCost A) := by
  have hv : realGevrey (ratioScale H A) v A :=
    gevrey.mono_parameter p.size (scale_spec p.size.pos p.size.nonneg).1
  exact realGevrey.times (realGevrey.times hv (p.branch a))
    (realGevrey.advance (p.branch b) B a)

theorem pair_diff (r : RatioInput B w H A) (hd : realGevrey H (v-w) D) (a b : Bool) :
    realGevrey (ratioScale H A) (pair B v a b - pair B w a b) (pairDiffCost A * D) := by
  have hj := (scale_spec p.size.pos p.size.nonneg).1
  have hw : realGevrey (ratioScale H A) w A := gevrey.mono_parameter r.size hj
  have hu : realGevrey (ratioScale H A) (v-w) D := gevrey.mono_parameter hd hj
  have hb := realGevrey.advance (p.branch b) B a
  have ha := realGevrey.times (realGevrey.times hu (p.branch a)) hb
  have hc := realGevrey.times (realGevrey.times hw (p.branch_diff r hd a)) hb
  have he := realGevrey.times (realGevrey.times hw (r.branch a))
    (realGevrey.advance (p.branch_diff r hd b) B a)
  have eqn : pair B v a b - pair B w a b =
      ((v-w) * kernel B v a) * (fun x => kernel B v b (B.advance a x)) +
      (w * (kernel B v a - kernel B w a)) * (fun x => kernel B v b (B.advance a x)) +
      (w * kernel B w a) * (fun x => (kernel B v b - kernel B w b) (B.advance a x)) := by
    funext x
    simp only [pair, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [eqn]
  exact gevrey.mono (realGevrey.plus (realGevrey.plus ha hc) he)
    (le_of_eq (by unfold pairDiffCost; ring))

theorem defect_diff (r : RatioInput B w H A) (hd : realGevrey H (v-w) D) :
    realGevrey (8*ratioScale H A) (defect B v - defect B w)
      (32 * ratioScale H A * (pairDiffCost A * D) * B.α⁻¹) := by
  have hf := p.pair_diff r hd false true
  refine ⟨mul_pos (by norm_num) hf.pos,
    ofReal_smooth_iff.mpr (p.prepared.defect_smooth.sub r.prepared.defect_smooth), ?_⟩
  exact p.prepared.defect_complex_sum_le r.prepared hf.nonneg hf.pos (fun i y => gevrey.deriv_le hf y i)

end RatioInput

theorem ratio_seed (B : Base) (hH : 24 ≤ H) :
    RatioInput B (seed B (bump 0.04)) H seedCost := by
  refine ⟨prepared_seed B, ?_, ?_⟩
  · intro x hx
    have hu := bump_four.uniform B (hx.trans (inner_min B))
    unfold margin
    linarith [bump_four.floor_pos]
  · exact gevrey.mono (gevrey.mono_parameter (seed_gevrey B) hH)
      (le_add_of_nonneg_right (by norm_num))

theorem ratio_perturb (hH : 24 ≤ H) (p : Perturb B (bump 0.04) u)
    (hu : realGevrey H u D) (hd : D ≤ 1) :
    RatioInput B (seed B (bump 0.04) + u) H seedCost := by
  refine ⟨prepared_perturb p (realGevrey.smooth hu), ?_, ?_⟩
  · exact fun _ hx => Perturb.lower bump_four p (hx.trans (inner_min B))
  · have hs : realGevrey H (seed B (bump 0.04)) (4 / ∫ t, raw 0.04 t) :=
      gevrey.mono_parameter (seed_gevrey B) hH
    exact gevrey.mono (realGevrey.plus hs hu) (add_le_add (le_refl _) hd)

theorem pair_seed (B : Base) (a b : Bool) :
    realGevrey (ratioScale 24 seedCost) (pair B (seed B (bump 0.04)) a b) (pairCost seedCost) :=
  (ratio_seed B le_rfl).pair_bound a b

theorem pair_perturb_diff (hH : 24 ≤ H) (p : Perturb B (bump 0.04) u)
    (hu : realGevrey H u D) (hd : D ≤ 1) (a b : Bool) :
    realGevrey (ratioScale H seedCost)
      (pair B (seed B (bump 0.04) + u) a b - pair B (seed B (bump 0.04)) a b)
      (pairDiffCost seedCost * D) :=
  (ratio_perturb hH p hu hd).pair_diff (ratio_seed B hH)
    (by rw [add_sub_cancel_left]; exact hu) a b

theorem gStar_gevrey (B : Base) :
    realGevrey (8*ratioScale 24 seedCost) (gStar B)
      (32 * ratioScale 24 seedCost * pairCost seedCost * B.α⁻¹) := by
  have hf := pair_seed B false true
  exact ⟨mul_pos (by norm_num) hf.pos, ofReal_smooth_iff.mpr (gStar_spec B).2.2.2,
    gStar_complex_sum_le B hf.nonneg hf.pos (fun i y => gevrey.deriv_le hf y i)⟩

end
end P61.Base.Seed
