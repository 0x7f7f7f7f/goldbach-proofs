import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Ad
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Weyl
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.ReflectOp

noncomputable section
open scoped Classical
namespace EIC

private theorem nRep_coordinates {K : Type} [Field K] [CharP K 3]
    (i : I) (z : K) (hz : z ≠ 0) (a : L) (ha : Rt a) :
    ∃ u : K, u ≠ 0 ∧ ∀ v : Space K,
      coord (nRep (x (K := K)) i z v) (EIC.refl (e i) a) = u * coord v a := by
  obtain ⟨u, hu, he⟩ := nRep_rv i z hz a ha
  have hr := rt_refl (rt_e i) ha
  have hv (b : L) (hb : Rt b) :
      coord (nRep (x (K := K)) i z (rv K b)) (EIC.refl (e i) a) = u * coord (rv K b) a := by
    by_cases h : a = b
    · subst b
      rw [he, coord_smul, coord_rv K _ hr, coord_rv K _ ha, ite_eq_left rfl, ite_eq_left rfl]
    · have hn : EIC.refl (e i) a ≠ EIC.refl (e i) b := by
        intro heq
        apply h
        have h₁ : weyl [i] a = weyl [i] b := heq
        rw [← weyl_left_inv [i] a, ← weyl_left_inv [i] b, h₁]
      obtain ⟨t, _, ht⟩ := nRep_rv i z hz b hb
      rw [ht, coord_smul, coord_rv K _ hr, coord_rv K _ ha, ite_eq_right hn, ite_eq_right h,
        mul_zero, mul_zero]
  refine ⟨u, hu, fun v => ?_⟩
  obtain ⟨g, hg⟩ := nRep_cart i z hz v.1
  rw [space_decomp v, map_add, hg, map_sum, coord_add, coord_cart, zero_add, coord_sum,
    coord_add, coord_cart, zero_add, coord_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, coord_smul, coord_smul, hv _ b.property, mul_left_comm]

theorem normalizer_coordinates {K : Type} [Field K] [CharP K 3] (m : Op K)
    (hm : m ∈ normalizer (x (K := K))) :
    ∃ l : List I, ∀ a : L, Rt a → ∃ t : K, t ≠ 0 ∧
      ∀ v : Space K, coord (m v) (weyl l a) = t * coord v a := by
  unfold normalizer at hm
  induction hm using Submonoid.closure_induction_left with
  | one =>
    exact ⟨[], fun a _ => ⟨1, one_ne_zero, fun v => by
      rw [one_apply_eq_self, weyl_nil, one_mul]⟩⟩
  | mul_left n hn m _ ih =>
    obtain ⟨i, z, hz, rfl⟩ := hn
    obtain ⟨l, hl⟩ := ih
    refine ⟨i :: l, fun a ha => ?_⟩
    obtain ⟨t, ht, he⟩ := hl a ha
    obtain ⟨u, hu, hf⟩ := nRep_coordinates i z hz _ (weyl_rt l ha)
    refine ⟨u * t, mul_ne_zero hu ht, fun v => ?_⟩
    rw [mul_apply_eq_comp, weyl_cons, hf, he, mul_assoc]

end EIC
