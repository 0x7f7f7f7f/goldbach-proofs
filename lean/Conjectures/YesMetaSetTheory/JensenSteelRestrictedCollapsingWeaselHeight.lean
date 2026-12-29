import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverCountableCopiedRootSelectedTruth
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverEarlyRootSelectedCopyRow
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverLeastWitnessActiveRecoveredUltrapower
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverLeastWitnessPassiveActualMerge
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverMiniUniverseCardinalUnbounded
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverRestrictedCollapsingWeaselHeight
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.LocalCoreOldRootCanonicalLabelInputs
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.StackCandidateCollapseExtensionality

theorem Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ μ' K X R N V A B π H κ κ' L θ slots cutSlots F G ν γ Γ c d Y S j σ
      W Rw cw i γw Ω : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (wTrans : M.TransitiveSet W) (wCode : YesMetaZFC.SetTheory.Internal.Smem_d I cw W Rw)
    (iteration : YesMetaZFC.SetTheory.Internal.Smap_d I ω cw c W X i) (wImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γw γ i)
    (wCofinality : M.IsCofinality I ν γw)
    (continuous : ∀ b, M.mem b γ → ∃ a z, M.mem a γw ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a z i ∧ M.mem b z)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
    (hull : M.IsRangeOf I H π)
    (hullInputs : M.mem ν σ → YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H ∧
      ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots F)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N) (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N) (original : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (restricted : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ θ X G) (below : M.MemberSubset θ L)
    (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U G ↔ M.mem a cutSlots ∧ ∃ U₀, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ θ G c d j)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal I Ω) (γΩ : M.mem γ Ω)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ YesMetaZFC.SetTheory.Internal.Sc_index_d γ a f)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal I ω χ ∧ M.CardinalLessOrEqual I L χ ∧
      M.CardinalLessOrEqual I G χ ∧
      ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D → M.mem f X →
        YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f → M.mem f G),
    M.mem Γ Ω ∧ ¬ M.mem Ω Y ∧ ∃ height, M.IsOrdinal height ∧ M.MemberSubset height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_restricted_collapsing_weasel_height_l
