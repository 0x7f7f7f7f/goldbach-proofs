import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Ad
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Signs
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RootAction

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [CommRing K]

theorem rootOp_rv_skew (K : Type) [CommRing K] {a b : L} (ha : Rt a) (hb : Rt b) :
    rootOp K a (rv K b) = -rootOp K b (rv K a) := by
  rw [rootOp_rv K ha hb, rootOp_rv K hb ha]
  by_cases he : b = -a
  · subst b
    simp only [neg_neg, ite_true, cor_neg]
  have he' : a ≠ -b := by
    intro h
    apply he
    rw [h, neg_neg]
  rw [ite_eq_right he, ite_eq_right he', add_comm b a]
  by_cases hc : Rt (a + b)
  · rw [ite_eq_left hc, ite_eq_left hc, sign_swap K ha hb hc, neg_smul]
  · rw [ite_eq_right hc, ite_eq_right hc, neg_zero]

private theorem ad_skew_ext (v : Space K)
    (hc : ∀ h, ad (cart h) v = -ad v (cart h))
    (hr : ∀ a, Rt a → ad (rv K a) v = -ad v (rv K a))
    (u : Space K) : ad u v = -ad v u := by
  let A : Op K :=
    { toFun := fun w => ad w v
      map_add' := by
        intro x y
        rw [ad_add]
        rfl
      map_smul' := by
        intro t x
        rw [ad_smul]
        rfl }
  have he : A = -ad v := op_ext hc hr
  exact LinearMap.congr_fun he u

theorem ad_cart_right (u : Space K) (h : I → K) :
    ad u (cart h) = -torOp h u := by
  rw [← ad_cart]
  apply ad_skew_ext
  · intro g
    rw [ad_cart, ad_cart, torOp_cart, torOp_cart, neg_zero]
  · intro a ha
    rw [ad_rv K ha, ad_cart, rootOp_cart, torOp_rv, neg_smul]

theorem ad_rv_right (u : Space K) {a : L} (ha : Rt a) :
    ad u (rv K a) = -rootOp K a u := by
  rw [← ad_rv K ha]
  apply ad_skew_ext
  · intro h
    rw [ad_cart, ad_cart_right, neg_neg]
  · intro b hb
    rw [ad_rv K hb, ad_rv K ha, rootOp_rv_skew K hb ha]

theorem ad_skew (u v : Space K) : ad u v = -ad v u := by
  apply ad_skew_ext
  · intro h
    rw [ad_cart, ad_cart_right, neg_neg]
  · intro a ha
    rw [ad_rv K ha, ad_rv_right v ha, neg_neg]

end EFC
