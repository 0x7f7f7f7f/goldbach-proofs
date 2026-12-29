import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyApplication
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverCountableBadTreeMeasuredTruth
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverEarlyRootCanonicalMatrixTarget
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverLeastWitnessBackgroundFullComparison
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverLeastWitnessPassiveStrategyCone
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverReflectedShortPrototypeNativeCopy
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.LocalCoreNonrootReturnedMeasure
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.LocalCoreOldRootTailThickRule
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.StackCandidateCollapsedLowFormula

theorem Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ κ' L L' K K' X R Y S N N' R₀ R₁ F F'
      cX cY b b' π σ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' K' Y S)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ' L' Y F')
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F)
    (coherent' : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ' L' Y F')
    (hm : YesMetaZFC.SetTheory.Internal.Smem_d I cX X R) (hn : YesMetaZFC.SetTheory.Internal.Smem_d I cY Y S)
    (hπ : YesMetaZFC.SetTheory.Internal.Smap_d I ω cX cY X Y π) (hκ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (h₀ : YesMetaZFC.SetTheory.Internal.Smem_d I b N R₀) (h₁ : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' R₁)
    (hσ : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω N R₀) (hωN : M.mem ω N)
    (hL : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d L L' σ) (hF : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d F F' σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d ω κ X π σ)
    (comparison' : YesMetaZFC.SetTheory.LargeCardinal.Ep_limit_d Z ω κ' L' Y S F'),
    ∃ q c C W q' c' C' W',
      YesMetaZFC.SetTheory.LargeCardinal.Ep_limit_d Z ω κ L X R F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_limit_d Z ω cX X cY Y π σ q q' c C W c' C' W' := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_background_full_comparison_of_copy_l
