import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.CoverLeastWitnessPassiveOriginalTipEdges
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.CoveringTerminalOwnerRootCommonRankFromCollapsedNumberings
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.StackSourceRecordRankCollect
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.CertifiedFirstMissingActivation
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.RegularCoveringEarlyHullToRange
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank.Support.RegularCoveringRangeToHull

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsedRootRank :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))
  ∀ {ω μ K K' O P W R c d f θ θ' α V τ Eroot X S t q δ L L' : M.Domain}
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
    (targetModel : YesMetaZFC.SetTheory.Internal.Smem_d I t X S)
    (shape : YesMetaZFC.SetTheory.V_d I δ X) (limδ : M.IsLimitOrdinal δ)
    (presentation : YesMetaZFC.SetTheory.Internal.Smap_d I ω c t W X q)
    (index : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L L' q)
    (inaccessible : YesMetaZFC.SetTheory.Internal.Sc_inaccessible_d ω X L')
    (lower : M.MemberSubset α L) (upper : M.MemberSubset L θ),
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      YesMetaZFC.SetTheory.Vr_d O α common ∧ YesMetaZFC.SetTheory.Vr_d W α common ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d α common ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d common common f ∧
      (∀ x, M.mem x common → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x f) ∧
      (∀ B, M.mem B O → M.MemberSubset B μ → M.mem B W) := by
  intro M C I
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_owner_root_common_rank_from_collapsed_numberings_l C
