import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CoverLeastWitnessActualCofinalStrategyBranch
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CoverOwnerFirstDisagreementRankNumberings
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.StackSourceRankExternalCofinality
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.StackThickForbiddenCriticalPoints
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.ThickHullGapClosurePointProduction
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.ThickHullGapDecreasingSeedHistory
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedActivationActualContinuation

theorem Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c d X R Y S j μ β P e : M.Domain}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y j)
    (fixBase : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ j)
    (fixMember : ∀ x, M.mem x μ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x j)
    (fixLength : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d β β j)
    (fixIndex : ∀ i, M.mem i β → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i j)
    (hP : M.mem P X) (power : YesMetaZFC.SetTheory.FilterZF.Source_d X μ P)
    (he : M.mem e X) (fn : YesMetaZFC.SetTheory.InnerModel.Fn0_d β P e)
    (onto : M.IsSetSurjectiveOnto I e β P),
    M.mem P Y ∧ YesMetaZFC.SetTheory.FilterZF.Source_d Y μ P ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d P P j ∧
      (∀ C, M.mem C P → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d C C j) ∧
      (∀ C, M.MemberSubset C μ → (M.mem C Y ↔ M.mem C X)) := by
  intro M Z I
  exact YesMetaZFC.SetTheory.Internal.Smap_d.enumerated_power_fixed_l Z
