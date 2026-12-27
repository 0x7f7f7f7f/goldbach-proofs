import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatioFirst

namespace P61.Base.Seed.First
noncomputable section

open Average

def pairScale : ℝ := ratioScale correctionScale seedCost
def errorScale : ℝ := 8 * pairScale
def errorCost : ℝ :=
  2 * (839808 * (pairCost seedCost * gevreyWeight (4*pairScale) 3) +
    16 * (pairDiffCost seedCost * correctionCost * gevreyWeight (4*pairScale) 1))

theorem pairScale_ge : correctionScale ≤ pairScale :=
  (scale_spec (by linarith [correctionScale_ge] : 0 < correctionScale) seedCost_pos.le).1

theorem pairScale_pos : 0 < pairScale := by linarith [pairScale_ge, correctionScale_ge]

theorem errorScale_pos : 0 < errorScale := mul_pos (by norm_num) pairScale_pos

theorem errorCost_pos : 0 < errorCost := by
  have hp := mul_pos (by norm_num : (0:ℝ) < 4) pairScale_pos
  exact mul_pos (by norm_num) (add_pos
    (mul_pos (by norm_num) (mul_pos pairCost_pos (gevreyWeight_pos hp _)))
    (mul_pos (by norm_num) (mul_pos (mul_pos pairDiffCost_pos correctionCost_pos)
      (gevreyWeight_pos hp _))))

variable {B : Base} {j : ℕ}

theorem corrected_error_order (h : Valid B j) (hB : threshold ≤ B.α) (n : ℕ) :
    Bound (iteratedDeriv n (twoError B (corrected B j)))
      ((839808 * (pairCost seedCost * gevreyWeight (4*pairScale) 3) +
          16 * (pairDiffCost seedCost * correctionCost * gevreyWeight (4*pairScale) 1)) *
        (B.α⁻¹)^2 * gevreyWeight (4*pairScale) n) := by
  have hs : realGevrey pairScale (pair B (seed B (bump 0.04)) false true)
      (pairCost seedCost) :=
    (ratio_seed B correctionScale_ge).pair_bound false true
  have hd : realGevrey pairScale
      (pair B (corrected B j) false true - pair B (seed B (bump 0.04)) false true)
      (pairDiffCost seedCost * (correctionCost * B.α⁻¹)) :=
    corrected_pair_diff h hB false true
  have he : Bound (iteratedDeriv (n+1)
      (pair B (corrected B j) false true - pair B (seed B (bump 0.04)) false true))
      ((pairDiffCost seedCost * correctionCost * gevreyWeight (4*pairScale) 1 *
        gevreyWeight (4*pairScale) n) * B.α⁻¹) :=
    fun x => (realGevrey.shifted hd n 1 x).trans (le_of_eq (by ring))
  intro x
  exact (quadratic h (corrected_ratio h hB).prepared n
    (realGevrey.shifted hs n 3) he x).trans (le_of_eq (by ring))

theorem corrected_error_gevrey (h : Valid B j) (hB : threshold ≤ B.α) :
    realGevrey errorScale (twoError B (corrected B j)) (errorCost * (B.α⁻¹)^2) := by
  have hn := errorCost_pos
  unfold errorCost at hn
  unfold errorScale errorCost
  rw [show 8*pairScale = 2*(4*pairScale) by ring, mul_assoc 2]
  apply realGevrey.by_order (corrected_ratio h hB).prepared.twoError_spec.2.2.2
    (mul_pos (by norm_num) pairScale_pos) _ (corrected_error_order h hB)
  exact mul_nonneg (by linarith only [hn]) (sq_nonneg _)

theorem uniform (B : Base) (hB : threshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j ∧ RatioInput B (corrected B j) correctionScale seedCost ∧
      realGevrey errorScale (twoError B (corrected B j)) (errorCost * (B.α⁻¹)^2) := by
  obtain ⟨j, hj, h⟩ := exists_valid B ((le_max_left _ _).trans hB)
  exact ⟨j, hj, h, corrected_ratio h hB, corrected_error_gevrey h hB⟩

theorem uniform_fourier (B : Base) (hB : threshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j ∧ Prepared B (corrected B j) ∧
      realGevrey errorScale (corrected B j) seedCost ∧
      (∀ a, realGevrey errorScale (kernel B (corrected B j) a) (probCost seedCost)) ∧
      realGevrey errorScale (twoError B (corrected B j)) (errorCost * (B.α⁻¹)^2) := by
  obtain ⟨j, hj, h, hv, he⟩ := uniform B hB
  have hp : pairScale ≤ errorScale := by unfold errorScale; linarith [pairScale_pos]
  exact ⟨j, hj, h, hv.prepared, gevrey.mono_parameter hv.size (pairScale_ge.trans hp),
    fun a => gevrey.mono_parameter (hv.branch a) hp, he⟩

end
end P61.Base.Seed.First
