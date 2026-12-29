import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
open scoped Classical
namespace WJS

variable {I k : Type} [Field k] [Fintype I]
abbrev Endo (I k : Type) [Field k] := (I → k) →ₗ[k] (I → k)
def nullity (L : Endo I k) := Module.finrank k (LinearMap.ker L)

structure Coordinates (L : Endo I k) where
  solve : Endo I k
  encode : (I → k) →ₗ[k] (Fin (nullity L) → k)
  embed : (Fin (nullity L) → k) →ₗ[k] (I → k)
  restore : ∀ x, embed (encode x) + solve (L x) = x
  recover : ∀ u, encode (embed u) = u
  vanish : ∀ u, L (embed u) = 0

lemma coords_exist (L : Endo I k) : Nonempty (Coordinates L) := by
  let A := LinearMap.range L
  let K := LinearMap.ker L
  obtain ⟨r,hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨p,hp⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let s := r.comp p
  have hs (x) : L (s (L x)) = L x := by
    have hx : p (L x) = L.rangeRestrict x := DFunLike.congr_fun hp (L.rangeRestrict x)
    change L (r (p (L x))) = L x
    rw [hx]
    exact congrArg Subtype.val (DFunLike.congr_fun hr (L.rangeRestrict x))
  let proj : (I → k) →ₗ[k] K := (LinearMap.id - s.comp L).codRestrict K (by
    intro x
    change L (x - s (L x)) = 0
    rw [map_sub,hs,sub_self])
  let E : K ≃ₗ[k] (Fin (nullity L) → k) := (Module.finBasis k K).equivFun
  refine ⟨⟨s,E.toLinearMap.comp proj,K.subtype.comp E.symm.toLinearMap,?_,?_,?_⟩⟩
  · intro x
    change (E.symm (E (proj x))).val + s (L x) = x
    rw [E.symm_apply_apply]
    exact sub_add_cancel x (s (L x))
  · intro v
    change E (proj (E.symm v).val) = v
    apply E.symm.injective
    rw [E.symm_apply_apply]
    apply Subtype.ext
    change (E.symm v).val - s (L (E.symm v).val) = (E.symm v).val
    rw [show L (E.symm v).val = 0 from (E.symm v).property,map_zero,sub_zero]
  · exact fun v => (E.symm v).property

def coords (L : Endo I k) : Coordinates L := Classical.choice (coords_exist L)
omit [Fintype I] in
lemma Coordinates.solve_image {L : Endo I k} (c : Coordinates L) (x : I → k) :
    L (c.solve (L x)) = L x := by
  have h := congrArg L (c.restore x)
  rwa [map_add,c.vanish,zero_add] at h

end WJS
