import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegTorus
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegJordan

/-! Jordan decomposition for the simultaneous scalar eigenspace. Uniqueness
of the decomposition gives equivariance with respect to conjugation and
scaling. Its semisimple part is inner by nondegeneracy of the Killing form. -/

noncomputable section
open scoped Classical
open ACG Module LieAlgebra
open ABEG.Geometry
namespace ABEG.Degree

variable {K : Type} [Field K] [CharZero K]

private theorem conjugate {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {N S : Module.End K V} (hc : Commute N S) (hn : IsNilpotent N) (hs : S.IsSemisimple)
    (g : V ≃ₗ[K] V) (c : K) (hg : g.conj (N+S) = c • (N+S)) :
    g.conj S = c • S := by
  let e := g.conjAlgEquiv K
  have he : (e S).IsSemisimple := by
    apply (LinearEquiv.isSemisimple_iff S (e S) g ?_).mp hs
    ext x
    simp [e]
  exact (Module.End.isNilpotent_isSemisimple_unique (hn.map e) he
    (hn.smul c) (Module.End.IsSemisimple_smul c hs)
    (hc.map e) ((hc.smul_left c).smul_right c)
    (by rw [← map_add, ← smul_add]; exact hg)).2

theorem ad_inj (K : Type) [Field K] [CharZero K] :
    Function.Injective (ad K (V8 K)) := by
  let _ := isKilling K
  intro x y h
  apply sub_eq_zero.mp
  apply (IsKilling.killingForm_nondegenerate K (V8 K)).1
  intro z
  rw [killingForm_apply_apply,map_sub,h,sub_self,LinearMap.zero_comp,map_zero]

variable [IsAlgClosed K] {H : GroupSet K} {A : Submodule K (V8 K)}

theorem jordan {y : V8 K} (hy : y ∈ sign H) (hcy : y ∈ central A) :
    ∃ z ∈ sign H, z ∈ central A ∧ (ad K (V8 K) z).IsSemisimple ∧
      IsNilpotent (ad K (V8 K) (y-z)) := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let _ := isKilling K
  let T := ad K (V8 K) y
  obtain ⟨N,hn',S,hs',hn,hs,ht⟩ := T.exists_isNilpotent_isSemisimple
  have hc : Commute N S :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs'
      (Algebra.commute_of_mem_adjoin_self hn').symm
  have hd := semisimple_derivation T S N (fun x w => leibniz_lie y x w) ht hs hn hc
  let D : LieDerivation K (V8 K) (V8 K) :=
    ⟨S,fun x w => by rw [hd,← lie_skew w,sub_neg_eq_add,add_comm]⟩
  obtain ⟨z,hz⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have he : ad K (V8 K) z = S := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply,hz]
  refine ⟨z,?_,?_,he.symm ▸ hs,?_⟩
  · intro a ha
    apply ad_inj K
    rw [map_smul,← LieAlgebra.conj_ad_apply,he]
    apply conjugate hc hn hs
    rw [← ht]
    change a.1.toLinearEquiv.conj (ad K (V8 K) y) = (a.2 : K) • ad K (V8 K) y
    rw [LieAlgebra.conj_ad_apply,hy a ha,map_smul]
  · apply mem_central.mpr
    intro x hx
    have htx : x ∈ T.maxGenEigenspace 0 := by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff,zero_smul]
      change ⁅y,x⁆ = 0
      rw [← lie_skew,mem_central.mp hcy _ hx,neg_zero]
    have hzero : S x = (0 : K) • x := by
      apply Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil htx
      · rw [ht]
        exact hc.add_left (Commute.refl S)
      · exact hs.isFinitelySemisimple
      · rwa [ht, add_sub_cancel_right]
    rw [← he,ad_apply,zero_smul] at hzero
    rw [← lie_skew,hzero,neg_zero]
  · rw [map_sub,he]
    change IsNilpotent (T-S)
    rwa [ht,add_sub_cancel_right]

theorem Toral.nil_part (ha : Toral H A) (hm : MaximalTorus H A)
    {y : V8 K} (hy : y ∈ sign H) (hcy : y ∈ central A) :
    ∃ z ∈ A, IsNilpotent (ad K (V8 K) (y-z)) := by
  obtain ⟨z,hz,hcz,hs,hn⟩ := jordan hy hcy
  exact ⟨z,ha.maximal_mem hm hz hcz hs,hn⟩

end ABEG.Degree
