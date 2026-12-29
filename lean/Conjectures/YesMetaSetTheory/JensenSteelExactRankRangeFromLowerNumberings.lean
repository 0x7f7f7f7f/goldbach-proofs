import Conjectures.YesMetaSetTheory.JensenSteelExactRankRangeFromLowerNumberings.Support.ExactRange

theorem Conjectures.YesMetaSetTheory.JensenSteelExactRankRangeFromLowerNumberings :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K K' O P W R c d f θ θ' α V : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K O P)
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K' W R)
    (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c W R)
    (ownerModel : YesMetaZFC.SetTheory.Internal.Smem_d I d O P)
    (compare : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d W O f)
    (critical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W f θ θ')
    (hαθ : M.mem α θ) (hV : M.mem V W) (rankW : YesMetaZFC.SetTheory.Vr_d W α V)
    (lim : M.IsLimitOrdinal α)
    (numberings : ∀ ζ, M.mem ζ α → ∃ A β e,
      M.mem A W ∧ YesMetaZFC.SetTheory.Vr_d W ζ A ∧ M.mem β θ ∧ M.mem e W ∧
      M.IsSetFunctionFromTo I e β A ∧ M.IsSetSurjectiveOnto I e β A),
    ∀ V', M.mem V' O → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V' f →
      ∀ y, M.mem y V' → ∃ x, M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f := by
  intro M Z I ω μ K K' O P W R c d f θ θ' α V
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_owner_root_rank_prefix_exact_range_of_numbering_l Z
