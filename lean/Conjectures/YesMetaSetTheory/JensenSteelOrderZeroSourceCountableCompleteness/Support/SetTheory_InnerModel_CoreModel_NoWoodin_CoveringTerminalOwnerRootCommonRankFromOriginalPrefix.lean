import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalOwnerRootCommonRankFromCollapsedNumberings

/-! # 原根真实秩前缀上的本地小编号

不再把整个原根呈示到背景累积层。先在原根内取临界点以下的真实相对秩
前缀，将原根的不可达闭包限制到该前缀，再把严格较低层的枚举图提升回原根。
这里仍明确接收原根的不可达闭包；由首次分歧或局部凝聚证明该闭包是后续
独立义务。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 原根的真实秩前缀提供本地秩大小证书；所有返回的枚举图仍属于原根。 -/
theoremₛ js_owner_root_numberings_from_original_prefix_l
    {ω μ K W R θ α L U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K W R)
    (rootClosure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω W)
    (rootInaccessible : Sc_inaccessible_d ω W L)
    (rankPrefix : Vr_d W θ U) (hU : M.mem U W) (hL : M.mem L U)
    (limθ : M.IsLimitOrdinal θ)
    (lower : M.MemberSubset α L) (upper : M.MemberSubset L θ) :
    ∀ ζ, M.mem ζ α → ∃ A β e,
      M.mem A W ∧ Vr_d W ζ A ∧ M.mem β θ ∧ M.mem e W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e β A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) e β A := by
  have pair := (root.algebra_l (ZF.modelsKP (ZFC.models_zf_l C))).pair
  have prefixClosure := Sc_inaccessible_closure_d.rank_l (ZFC.models_zf_l C) root.transitive pair hU rankPrefix limθ rootClosure
  have prefixInaccessible := Sc_inaccessible_d.rank_l (ZFC.models_zf_l C) root.transitive pair hU rankPrefix limθ hL rootInaccessible
  have sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U L := (prefixClosure L prefixInaccessible).2
  intro ζ hζ
  obtain_dep ⟨A, β, e, hA, rankA, hβ, he, bij⟩ := sizes.lower ζ (lower ζ hζ)
  have rankWA := Vr_d.of_rank_l root.transitive hU rankPrefix hA rankA
  exact ⟨A, β, e, root.transitive U hU A hA, rankWA, upper β hβ,
    root.transitive U hU e he, bij.1.1, bij.2⟩

/-- 用原根前缀编号直接取得末端比较的共同相对秩段，取代背景层呈示路线。 -/
theoremₛ js_owner_root_common_rank_from_original_prefix_l
    {ω μ K K' O P W R c d f θ θ' α V τ Eroot L U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W f θ θ') (hαθ : M.mem α θ)
    (hV : M.mem V W) (rankW : Vr_d W α V)
    (sharedRoot : Ja_value_d Eroot τ V) (height : Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α)
    (rootClosure : Sc_inaccessible_closure_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω W)
    (rootInaccessible : Sc_inaccessible_d ω W L)
    (rankPrefix : Vr_d W θ U) (hU : M.mem U W) (hL : M.mem L U)
    (limθ : M.IsLimitOrdinal θ)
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
    (js_owner_root_numberings_from_original_prefix_l C root
      rootClosure rootInaccessible rankPrefix hU hL limθ lower upper)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
