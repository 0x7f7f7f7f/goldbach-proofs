import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.BoostPaths

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ
open Boost

theorem boosted (t : ℝ) (ht : 0 < t) :
    ∃ s r : ℝ, |s| = t ∧ R < r ∧ ¬ Summable (fun n => mass s n * r⁻¹ ^ n) := by
  obtain ⟨s,r,w,hs,hr,hw,h⟩ := subeigen t ht
  refine ⟨s,r,hs,hr,fun hsum => ?_⟩
  have hr' := rad_pos.trans hr
  obtain ⟨n, hn⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  apply hn.not_ge
  calc
    (1 : ℝ) = r ^ n * r⁻¹ ^ n := by rw [← mul_pow, mul_inv_cancel₀ hr'.ne', one_pow]
    _ ≤ mass s n * r⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (paths_lower s r hr w hw h n) (by positivity)

end ATQ
