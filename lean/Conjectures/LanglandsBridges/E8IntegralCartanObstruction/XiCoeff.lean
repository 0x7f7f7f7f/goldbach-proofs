import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.JetData
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Skew

noncomputable section
open scoped Classical
namespace EIC

theorem ad_xi_pos {K : Type} [Field K] [CharP K 3] (X : Space K) (b : L)
    (hb : Rt b) (hh : 0 < ht b) :
    coord (ad X (xi K)) b = ∑ i : I, (xiCoeff b i : K) * coord X (b + e i) := by
  rw [xi, map_sum, coord_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi := rt_neg (rt_e i)
  have hne : b ≠ -e i := by
    intro he
    rw [he, ht_neg, show ht (e i) = 1 by simp [ht, e]] at hh
    omega
  rw [ad_rv_right X hi, coord_neg, coord_rootOp _ _ hb, ite_eq_right hne, zero_add,
    sub_neg_eq_add]
  by_cases h : Rt (b + e i)
  · have hr : Rt (-e i + (b + e i)) := by
      rw [add_comm, add_neg_cancel_right]
      exact hb
    rw [sign_swap K hi h hr, neg_mul, neg_neg, xiCoeff, ite_eq_left h]
    unfold sign
    split <;> simp
  · rw [coord_not X h, mul_zero, mul_zero, neg_zero]

theorem first_row {K : Type} [Field K] [CharP K 3] (c : K) (X Z : Space K)
    (hz : Z = c • rv K beta + ad X (xi K)) (b : L) (hb : Rt b) (hh : 0 < ht b) :
    coord Z b = (if b = beta then c else 0) +
      ∑ i : I, (xiCoeff b i : K) * coord X (b + e i) := by
  rw [hz, coord_add, coord_smul, coord_rv K beta hb, ad_xi_pos X b hb hh]
  split <;> simp

end EIC
