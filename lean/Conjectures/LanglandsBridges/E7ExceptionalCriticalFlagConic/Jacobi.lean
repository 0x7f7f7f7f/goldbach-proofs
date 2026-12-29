import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Skew
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RootBracket

noncomputable section
open scoped Classical
namespace EFC

section
variable {K : Type} [CommRing K]

-- The same weight formula covers opposite roots because the Cartan subspace has weight zero.
private theorem tor_weight (h : I → K) {a b : L} (ha : Rt a) (hb : Rt b) :
    torOp h (rootOp K a (rv K b)) =
      (charge a h + charge b h) • rootOp K a (rv K b) := by
  rw [rootOp_rv K ha hb]
  by_cases he : b = -a
  · rw [ite_eq_left he, he, charge_neg_left, add_neg_cancel, zero_smul, map_neg, cor,
      torOp_cart, neg_zero]
  rw [ite_eq_right he]
  split
  · rw [map_smul, torOp_rv, charge_add_left, smul_comm]
  · rw [map_zero, smul_zero]

private theorem bracket_cart_cart (h g : I → K) :
    ad (ad (cart h) (cart g)) = ad (cart h) * ad (cart g) - ad (cart g) * ad (cart h) := by
  rw [ad_cart, ad_cart, torOp_cart, ad_zero]
  refine (sub_eq_zero.mpr (op_ext ?_ ?_)).symm
  · intro u
    simp only [mul_apply_eq_comp, torOp_cart, map_zero]
  · intro a _
    simp only [mul_apply_eq_comp, torOp_rv, map_smul]
    exact smul_comm _ _ _

private theorem bracket_cart_rv (h : I → K) {a : L} (ha : Rt a) :
    ad (ad (cart h) (rv K a)) = ad (cart h) * ad (rv K a) - ad (rv K a) * ad (cart h) := by
  rw [ad_cart, torOp_rv, ad_smul, ad_rv K ha]
  apply op_ext
  · intro g
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, rootOp_cart,
      torOp_cart, map_smul, torOp_rv, map_zero, sub_zero]
    exact smul_comm _ _ _
  · intro b hb
    rw [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      tor_weight h ha hb, torOp_rv, map_smul, add_smul, add_sub_cancel_right]

private theorem bracket_reverse {u v : Space K}
    (h : ad (ad u v) = ad u * ad v - ad v * ad u) :
    ad (ad v u) = ad v * ad u - ad u * ad v := by
  rw [ad_skew v u, ad_neg, h, neg_sub]

-- Extend in one argument. Skew symmetry will let us use this for the other argument as well.
private theorem bracket_extend (u : Space K)
    (hc : ∀ h, ad (ad u (cart h)) = ad u * ad (cart h) - ad (cart h) * ad u)
    (hr : ∀ a, Rt a → ad (ad u (rv K a)) = ad u * ad (rv K a) - ad (rv K a) * ad u)
    (v : Space K) : ad (ad u v) = ad u * ad v - ad v * ad u := by
  rw [space_decomp v, map_add, ad_add, ad_add, mul_add, add_mul, hc,
    map_sum, ad_sum, ad_sum, Finset.mul_sum, Finset.sum_mul, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, ad_smul, ad_smul, hr b.val b.property, smul_sub, mul_smul_comm, smul_mul_assoc]

private theorem root_act_ad {a b : L} (ha : Rt a) (hb : Rt b) :
    ad (rootOp K a (rv K b)) =
      if b = -a then -torOp (cor K a).1 else if Rt (a + b) then
        sign K a b • rootOp K (a + b) else (0 : Op K) := by
  rw [rootOp_rv K ha hb]
  split_ifs with he hs
  · rw [ad_neg, cor, ad_cart]
    rfl
  · rw [ad_smul, ad_rv K hs]
  · rw [ad_zero]

private theorem bracket_rv_rv {a b : L} (ha : Rt a) (hb : Rt b) :
    ad (ad (rv K a) (rv K b)) =
      ad (rv K a) * ad (rv K b) - ad (rv K b) * ad (rv K a) := by
  rw [ad_rv K ha, ad_rv K hb]
  apply op_ext
  · intro h
    rw [ad_cart_right, tor_weight h ha hb, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, rootOp_cart, rootOp_cart, map_smul, map_smul,
      rootOp_rv_skew K hb ha, add_smul, neg_smul, neg_smul, smul_neg]
    abel
  · intro c hc
    rw [root_act_ad ha hb, root_bracket_rv_ring K ha hb hc]

theorem ad_bracket_ring (u v : Space K) : ad (ad u v) = ad u * ad v - ad v * ad u := by
  apply bracket_extend
  · intro h
    exact bracket_reverse (bracket_extend _ (bracket_cart_cart h)
      (fun _ ha => bracket_cart_rv h ha) u)
  · intro a ha
    exact bracket_reverse (bracket_extend _ (fun h => bracket_reverse (bracket_cart_rv h ha))
      (fun _ hb => bracket_rv_rv ha hb) u)

end

theorem ad_bracket {K : Type} [Field K] [CharP K 3] (u v : Space K) :
    ad (ad u v) = ad u * ad v - ad v * ad u :=
  ad_bracket_ring u v

end EFC
