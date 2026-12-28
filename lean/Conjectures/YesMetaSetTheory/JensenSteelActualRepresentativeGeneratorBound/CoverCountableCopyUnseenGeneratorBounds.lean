import Conjectures.YesMetaSetTheory.JensenSteelActualRepresentativeGeneratorBound.CoverCountableCopyGeneratorTransport
import Conjectures.YesMetaSetTheory.JensenSteelActualRepresentativeGeneratorBound.CoverCountableCopyActualExchange

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

section ActualRepresentative

theoremₛ js_generator_actual_representative_coordinate_l
    (Z : M.Models ZF)
    {κ X lam j η ξ : M.Domain}
    (hlam : M.IsOrdinal lam)
    (gen : Je_generator_d κ X lam j η)
    (hξlam : M.mem ξ lam)
    (repr : Je_ordinal_image_d κ X j ξ η) :
    η = ξ ∨ M.mem η ξ := by
  have hη : M.IsOrdinal η := hlam.mem gen.1
  have hξ : M.IsOrdinal ξ := hlam.mem hξlam
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hξ hη with same | below | above
  · exact Or.inl same.symm
  · exact (gen.2.2 ⟨ξ, below, repr⟩).elim
  · exact Or.inr above

theoremₛ js_generator_bound_of_actual_representative_l
    (Z : M.Models ZF)
    {κ X lam j η ξ θ : M.Domain}
    (hlam : M.IsOrdinal lam) (hθ : M.IsOrdinal θ)
    (gen : Je_generator_d κ X lam j η)
    (hξlam : M.mem ξ lam)
    (repr : Je_ordinal_image_d κ X j ξ η)
    (hξθ : M.mem ξ θ) :
    M.mem η θ := by
  rcases js_generator_actual_representative_coordinate_l Z hlam gen hξlam repr with same | above
  · exact same.symm ▸ hξθ
  · exact hθ.transitive ξ hξθ η above

end ActualRepresentative

section SeenOrLength

theoremₛ js_copy_generator_seen_or_length_bound_l
    (Z : M.Models ZF)
    {ω κ κ' ell ell' X R Y S O O' V V' P P' Rₚ Rₚ'
      c c' b b' q q' σ π j j' k η' θ : M.Domain}
    (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hO : M.TransitiveSet O)
    (hP : M.TransitiveSet P) (hP' : M.TransitiveSet P')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (mTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V)
    (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP Z)) q P Rₚ)
    (mdl' : Smem_d (kp_pair_l (ZF.modelsKP Z)) q' P' Rₚ')
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X Y π)
    (hj' : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' q' Y P' j')
    (hk : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω q q' P P' k)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (hκπ : Rd_entry_d κ κ' π)
    (hκσ : Rd_entry_d κ κ' σ)
    (hLσ : Rd_entry_d ell ell' σ)
    (hLk : Rd_entry_d ell ell' k)
    (hκ : M.IsOrdinal κ) (hell : M.IsOrdinal ell)
    (commute : ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j →
      Rd_entry_d x' y' j' → Rd_entry_d y y' k)
    (fixed : ∀ a a', M.mem a ell → Rd_entry_d a a' σ → Rd_entry_d a a' k)
    (gen' : Je_generator_d κ' Y ell' j' η')
    (hθ : M.IsOrdinal θ)
    (lengthBound : ell' = θ ∨ M.mem ell' θ) :
    (∃ η, Rd_entry_d η η' k ∧ Je_generator_d κ X ell j η ∧
      Rd_entry_d η η' σ) ∨ M.mem η' θ := by
  by_cases seen : ∃ preimage, Rd_entry_d preimage η' k
  · obtain ⟨preimage, hit⟩ := seen
    obtain ⟨original, edge⟩ := js_generator_image_reflection_l Z hω hX hY hO hP hP'
      mSource mTarget mOwner mOwner' mdl mdl' hπ hj' hk hσ hκπ hκσ hLσ hLk hκ hell
      commute fixed hit gen'
    exact Or.inl ⟨preimage, hit, original, edge⟩
  · refine Or.inr ?_
    rcases lengthBound with same | before
    · exact same.symm ▸ gen'.1
    · exact hθ.transitive ell' before η' gen'.1

theoremₛ js_copy_generator_bound_of_length_l
    (Z : M.Models ZF)
    {ω κ κ' ell ell' X R Y S O O' V V' P P' Rₚ Rₚ'
      c c' b b' q q' σ π j j' k η' lambdaValue lambdaValue' : M.Domain}
    (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hO : M.TransitiveSet O)
    (hP : M.TransitiveSet P) (hP' : M.TransitiveSet P')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (mTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V)
    (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP Z)) q P Rₚ)
    (mdl' : Smem_d (kp_pair_l (ZF.modelsKP Z)) q' P' Rₚ')
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X Y π)
    (hj' : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' q' Y P' j')
    (hk : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω q q' P P' k)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (hκπ : Rd_entry_d κ κ' π)
    (hκσ : Rd_entry_d κ κ' σ)
    (hLσ : Rd_entry_d ell ell' σ)
    (hLk : Rd_entry_d ell ell' k)
    (hκ : M.IsOrdinal κ) (hell : M.IsOrdinal ell)
    (commute : ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j →
      Rd_entry_d x' y' j' → Rd_entry_d y y' k)
    (fixed : ∀ a a', M.mem a ell → Rd_entry_d a a' σ → Rd_entry_d a a' k)
    (sourceGeneratorBound :
      ∀ η, Je_generator_d κ X ell j η → M.mem η lambdaValue)
    (lambdaImage : Rd_entry_d lambdaValue lambdaValue' σ)
    (gen' : Je_generator_d κ' Y ell' j' η')
    (hlambda : M.IsOrdinal lambdaValue')
    (lengthBound : ell' = lambdaValue' ∨ M.mem ell' lambdaValue') :
    M.mem η' lambdaValue' := by
  rcases js_copy_generator_seen_or_length_bound_l Z hω hX hY hO hP hP'
      mSource mTarget mOwner mOwner' mdl mdl' hπ hj' hk hσ hκπ hκσ hLσ hLk hκ hell
      commute fixed gen' hlambda lengthBound with
    ⟨preimage, _, original, edge⟩ | unseenBound
  · exact (hσ.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mOwner mOwner'
      edge lambdaImage).mp (sourceGeneratorBound preimage original)
  · exact unseenBound

end SeenOrLength

theoremₛ js_actual_extender_nu_of_floor_generator_bound_l
    (ZC : M.Models ZFC)
    {X κ floor lam j ν : M.Domain}
    (hν : M.IsOrdinal ν)
    (floorEq : ν = floor)
    (bound : ∀ η, Je_generator_d κ X lam j η → M.mem η ν) :
    Js_actual_extender_nu_d X κ floor lam j ν := by
  refine ⟨hν, Or.inl floorEq, bound, ?_⟩
  intro θ _ floorθ _
  rcases floorθ with same | before
  · exact Or.inl (floorEq.trans same.symm)
  · exact Or.inr (floorEq ▸ before)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
