import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Ad
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Skew
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.TwoList
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.TwoRoots

noncomputable section
open scoped Classical
namespace EIC

theorem high_zero {K : Type} [Field K] [CharP K 3] (X Z : Space K)
    (hx : ∀ b ∈ twos, coord X b = 0)
    (hz : ∀ b : L, Rt b → 0 < b 3 → coord Z b = 0)
    (a : L) (ha : Rt a) (hh : a 3 = 2) : coord (ad X Z) a = 0 := by
  have hz' (b : L) (hb : 0 < b 3) : coord Z b = 0 := by
    by_cases h : Rt b
    · exact hz b h hb
    · exact coord_not _ h
  have ht : coord (torOp X.1 Z) a = 0 := by
    have hza := hz' a (by omega)
    rw [coord_rt _ ha] at hza ⊢
    exact mul_eq_zero_of_right _ hza
  rw [ad, LinearMap.add_apply, coord_add, ht, zero_add, LinearMap.sum_apply, coord_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [LinearMap.smul_apply, coord_smul]
  by_cases h : 2 ≤ b.val 3
  · have hb := hx _ (two_cover _ b.property h)
    rw [coord_rt _ b.property] at hb
    exact mul_eq_zero_of_left hb _
  · have hne : a ≠ b.val := by
      intro he
      rw [← he] at h
      omega
    have hpos : 0 < (a - b.val) 3 := by rw [Pi.sub_apply]; omega
    rw [coord_rootOp _ _ ha, ite_eq_right hne, hz' _ hpos, mul_zero, zero_add, mul_zero]

theorem highA_rt : Rt highA := by decide +kernel
theorem highB_rt : Rt highB := by decide +kernel
theorem highA_ht : 0 < ht highA := by decide +kernel
theorem highB_ht : 0 < ht highB := by decide +kernel

private theorem high_beta_rt : Rt beta := by decide +kernel

variable {K : Type} [CommRing K]

theorem ad_beta_A (X : Space K) : coord (ad X (rv K beta)) highA = 0 := by
  have hne : highA ≠ beta := by decide +kernel
  have hnot : ¬ Rt (highA - beta) := by decide +kernel
  rw [ad_rv_right X high_beta_rt, coord_neg, coord_rootOp _ _ highA_rt,
    ite_eq_right hne, coord_not _ hnot, mul_zero, zero_add, neg_zero]

theorem ad_beta_B (X : Space K) : coord (ad X (rv K beta)) highB = coord X pivot := by
  have hne : highB ≠ beta := by decide +kernel
  have he : highB - beta = pivot := by decide +kernel
  have hs : D beta pivot % 2 ≠ 0 := by decide +kernel
  rw [ad_rv_right X high_beta_rt, coord_neg, coord_rootOp _ _ highB_rt,
    ite_eq_right hne, zero_add, he, sign, ite_eq_right hs, neg_one_mul, neg_neg]

end EIC
