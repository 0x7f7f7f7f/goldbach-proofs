import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioScale

open scoped ContDiff

namespace P61.Base.Seed.First
noncomputable section

open Average

def gScale : ℝ := 8 * ratioScale 24 seedCost
def gCost : ℝ := 32 * ratioScale 24 seedCost * pairCost seedCost
def correctionScale : ℝ := 8 * gScale

def inputCost : ℝ :=
  2 * ((21^2 * gevreyWeight (4*gScale) 0 +
        2*21*162 * gevreyWeight (4*gScale) 2 +
        162^2 * gevreyWeight (4*gScale) 4) * gCost)

def correctionCost : ℝ := liftCost * inputCost

def threshold : ℝ :=
  max 289 (max (4 * inputCost / tolerance (bump 0.04)) correctionCost)

theorem seedCost_pos : 0 < seedCost := by
  have hp := raw_integral (by norm_num : (0:ℝ) < 0.04)
  unfold seedCost
  positivity

theorem probCost_pos : 0 < probCost seedCost := by
  have hm := margin_pos
  have hp := seedCost_pos
  unfold probCost
  positivity

theorem pairCost_pos : 0 < pairCost seedCost :=
  mul_pos (mul_pos seedCost_pos probCost_pos) probCost_pos

theorem pairDiffCost_pos : 0 < pairDiffCost seedCost := by
  have hp := probCost_pos
  have hm := margin_pos
  have hs := seedCost_pos
  unfold pairDiffCost diffCost
  positivity

theorem base_scale : 24 ≤ ratioScale 24 seedCost :=
  (scale_spec (by norm_num : (0:ℝ) < 24) seedCost_pos.le).1

theorem gScale_pos : 0 < gScale := by unfold gScale; linarith [base_scale]

theorem correctionScale_ge : 24 ≤ correctionScale := by
  unfold correctionScale gScale
  linarith [base_scale]

theorem gCost_pos : 0 < gCost :=
  mul_pos (mul_pos (by norm_num) (by linarith [base_scale])) pairCost_pos

theorem inputCost_pos : 0 < inputCost := by
  have h := gevreyWeight_pos (show 0 < 4*gScale from mul_pos (by norm_num) gScale_pos)
  have h₀ := h 0
  have h₂ := h 2
  have h₄ := h 4
  have hg := gCost_pos
  unfold inputCost
  positivity

theorem correctionCost_pos : 0 < correctionCost := mul_pos liftCost_pos inputCost_pos

variable {B : Base} {j : ℕ}

theorem input_gevrey (h : Valid B j) :
    realGevrey correctionScale (input B j) (inputCost * B.α⁻¹) := by
  have hg : realGevrey gScale (gStar B) (gCost * B.α⁻¹) := gStar_gevrey B
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have hH := gScale_pos
  have hc : 0 ≤ (21^2 * gevreyWeight (4*gScale) 0 +
        2*21*162 * gevreyWeight (4*gScale) 2 +
        162^2 * gevreyWeight (4*gScale) 4) * gCost * B.α⁻¹ := by
    have hpos := mul_pos inputCost_pos B.r_pos
    unfold inputCost at hpos
    linarith only [hpos]
  unfold correctionScale inputCost
  rw [show 8*gScale = 2*(4*gScale) by ring, mul_assoc 2]
  apply realGevrey.by_order (input_spec B j).1 (by positivity) hc
  intro n x
  have hd := h.size hs hp hz n (realGevrey.shifted hg n 0)
    (realGevrey.shifted hg n 2) (realGevrey.shifted hg n 4) x
  exact hd.trans (le_of_eq (by ring))

theorem small_input (h : Valid B j) (hB : threshold ≤ B.α) :
    Bound (input B j) (tolerance (bump 0.04)/4) := by
  have he : 4 * inputCost / tolerance (bump 0.04) ≤ B.α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hh : inputCost * B.α⁻¹ ≤ tolerance (bump 0.04)/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ B.alpha_pos]
    linarith [(div_le_iff₀ (tolerance_pos bump_four)).mp he]
  intro x
  apply le_trans _ hh
  simpa using (gevrey.norm_le (input_gevrey h) x)

theorem lift_limit (hB : threshold ≤ B.α) : correctionCost * B.α⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_iff₀ B.alpha_pos, one_mul]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans hB)

theorem neg_lift_perturb (h : Valid B j) (hB : threshold ≤ B.α) :
    Perturb B (bump 0.04) (-lift B (input B j)) := by
  rw [← lift_neg]
  exact lift_perturb (g := -(input B j)) B (input_spec B j).1.neg
    (fun x => by simpa using small_input h hB x)

theorem neg_lift_gevrey (h : Valid B j) :
    realGevrey correctionScale (-lift B (input B j)) (correctionCost * B.α⁻¹) := by
  rw [correctionCost, mul_assoc]
  exact realGevrey.negative (realGevrey.lift_bound (input_gevrey h) correctionScale_ge B)

theorem corrected_ratio (h : Valid B j) (hB : threshold ≤ B.α) :
    RatioInput B (corrected B j) correctionScale seedCost := by
  rw [corrected, sub_eq_add_neg]
  exact ratio_perturb correctionScale_ge (neg_lift_perturb h hB)
    (neg_lift_gevrey h) (lift_limit hB)

theorem corrected_pair_diff (h : Valid B j) (hB : threshold ≤ B.α) (a b : Bool) :
    realGevrey (ratioScale correctionScale seedCost)
      (pair B (corrected B j) a b - pair B (seed B (bump 0.04)) a b)
      (pairDiffCost seedCost * (correctionCost * B.α⁻¹)) := by
  rw [corrected, sub_eq_add_neg]
  exact pair_perturb_diff correctionScale_ge (neg_lift_perturb h hB)
    (neg_lift_gevrey h) (lift_limit hB) a b

end
end P61.Base.Seed.First
