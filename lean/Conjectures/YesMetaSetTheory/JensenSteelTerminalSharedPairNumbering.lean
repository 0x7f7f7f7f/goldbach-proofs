import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSelectedDerived
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullPowerHitBound
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveRowRecovery
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalSharedNumbering
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreNativeCutDisagreement
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyArithmeticOracleExistence
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighLabelSchedule
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCofinalIndexChoice
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalSeparatedStationaryPair

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K' W S K O R c d j χ χ' : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K' W S →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K O R →
    YesMetaZFC.SetTheory.Internal.Smem_d I c W S →
    YesMetaZFC.SetTheory.Internal.Smem_d I d O R →
    YesMetaZFC.SetTheory.Internal.Smap_d I ω c d W O j →
    YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W j χ χ' →
    M.mem μ χ → M.MemberSubset ω μ →
    ∃ P q, M.mem P W ∧ M.mem q W ∧ M.mem P O ∧ M.mem q O ∧ M.mem μ O ∧
      M.IsCartesianProduct I P μ μ ∧ M.IsSetInjectionFromTo I q P μ ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d P P j ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q q j := by
  intro M Z I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_owner_short_pairing_source_l M Z
