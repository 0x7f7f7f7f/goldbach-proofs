import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalOwnerRootCommonRankFromNumbering
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # Rank numberings from a collapse into an ambient rank stage

If the comparison root has a presentation into an actual stage of the ambient
cumulative hierarchy, an inaccessible bound in that presentation supplies
the short numberings in the root itself. The presentation and the comparison
to the owner may be different maps.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- Reflect the actual ambient-stage enumeration certificate through the
    root presentation, retaining the numberings in the root. -/
theoremₛ js_owner_root_numberings_from_collapsed_rank_l
    {ω μ K W R c X S d q δ L L' α θ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K W R) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c W R)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d X S) (shape : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ X) (limδ : M.IsLimitOrdinal δ)
    (presentation : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d W X q) (index : Rd_entry_d L L' q)
    (inaccessible : Sc_inaccessible_d ω X L')
    (lower : M.MemberSubset α L) (upper : M.MemberSubset L θ) :
    ∀ ζ, M.mem ζ α → ∃ A β e,
      M.mem A W ∧ Vr_d W ζ A ∧ M.mem β θ ∧ M.mem e W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e β A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e β A := by
  have ambientSizes := sc_v_rank_size_l C root.omega limδ shape inaccessible
  have rootSizes := (presentation.rank_size_l (ZFC.models_zf_l C) root.omega root.transitive
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) shape) rootModel targetModel index).mpr ambientSizes
  intro ζ hζ
  obtain_dep ⟨A, β, e, hA, rankA, hβ, he, bij⟩ := rootSizes.lower ζ (lower ζ hζ)
  exact ⟨A, β, e, hA, rankA, upper β hβ, he, bij.1.1, bij.2⟩

/-- Use the reflected numberings to construct the actual common rank segment
    for the owner comparison. -/
theoremₛ js_owner_root_common_rank_from_collapsed_numberings_l
    {ω μ K K' O P W R c d f θ θ' α V τ Eroot
      X S t q δ L L' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W f θ θ') (hαθ : M.mem α θ)
    (hV : M.mem V W) (rankW : Vr_d W α V)
    (sharedRoot : Ja_value_d Eroot τ V) (height : Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t X S) (shape : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ X) (limδ : M.IsLimitOrdinal δ)
    (presentation : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c t W X q) (index : Rd_entry_d L L' q)
    (inaccessible : Sc_inaccessible_d ω X L')
    (lower : M.MemberSubset α L) (upper : M.MemberSubset L θ) :
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      Vr_d O α common ∧ Vr_d W α common ∧
      Ra_height_d α common ∧ Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      Rd_entry_d common common f ∧
      (∀ x, M.mem x common → Rd_entry_d x x f) ∧
      (∀ B, M.mem B O → M.MemberSubset B μ → M.mem B W) := by
  exact js_owner_root_common_rank_prefix_of_numbering_l (ZFC.models_zf_l C) owner root
    rootModel ownerModel compare critical hαθ hV rankW sharedRoot height hμV lim
    (js_owner_root_numberings_from_collapsed_rank_l C root rootModel targetModel
      shape limδ presentation index inaccessible lower upper)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
