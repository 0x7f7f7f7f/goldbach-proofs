import Conjectures.YesMetaSetTheory.JensenSteelCommonRankFromCriticalComparison.Support

theorem Conjectures.YesMetaSetTheory.JensenSteelCommonRankFromCriticalComparison :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K K' O P W R c d f θ θ' α V τ Eroot : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K O P)
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K' W R)
    (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c W R)
    (ownerModel : YesMetaZFC.SetTheory.Internal.Smem_d I d O P)
    (compare : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d W O f)
    (critical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W f θ θ')
    (hαθ : M.mem α θ) (hV : M.mem V W) (rankW : YesMetaZFC.SetTheory.Vr_d W α V)
    (sharedRoot : YesMetaZFC.SetTheory.InnerModel.Ja_value_d Eroot τ V)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α)
    (exactRange : ∀ V', M.mem V' O → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d V V' f →
      ∀ y, M.mem y V' → ∃ x, M.mem x V ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f),
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      YesMetaZFC.SetTheory.Vr_d O α common ∧ YesMetaZFC.SetTheory.Vr_d W α common ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d α common ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d common common f ∧
      (∀ x, M.mem x common → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x f) ∧
      (∀ C, M.mem C O → M.MemberSubset C μ → M.mem C W) := by
  intro M Z I ω μ K K' O P W R c d f θ θ' α V τ Eroot
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_owner_root_common_rank_prefix_of_critical_comparison_l Z
