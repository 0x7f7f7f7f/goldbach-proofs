import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverCountableBadTreeSimultaneousRealization
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverEarlyRootCanonicalMatrixTrace
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverLeastWitnessActiveBackgroundFactor
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverReflectedShortPrototypeFactor
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.LocalCoreCollapsingWeaselCofinality
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.LocalCoreOldRootSelectedTailReflection
import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.StackCandidateCollapsedPassiveRows

theorem Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K L X R F O θ slots G J Ograph Zgraph A p T S q Y V : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω μ L X F)
    (owner : M.TransitiveSet O) (owned : M.mem F O)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω μ O X)
    (below : M.MemberSubset θ L)
    (comparison : YesMetaZFC.SetTheory.LargeCardinal.Ep_limit_d Z ω μ L X R F)
    (rows : ∀ a U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω μ θ X R G J Ograph Zgraph A p T S)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T S q Y V),
    YesMetaZFC.SetTheory.Wf_rel_d Y V := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_full_limit_restricted_wf_l
