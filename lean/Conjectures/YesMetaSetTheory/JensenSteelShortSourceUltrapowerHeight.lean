import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverCountablePositiveRootSupportRelation
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverEarlyRootFirstJensenNameMatch
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverLeastWitnessActiveExtension
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.LocalCoreSkolemSelectedCanonicalInput
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.ShortSourceUltrapowerHeight
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.StackIterationRestrictedUltrapowerCandidate

theorem Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ L X R F c d Y S j Ω A a δ supportOrdinal : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a X)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ X) (δΩ : M.mem δ Ω)
    (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (background : M.IsUncountableCardinal I ω Ω)
    (supportOrdinalΩ : M.mem supportOrdinal Ω)
    (supports : M.MemberSubset L supportOrdinal),
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_short_jensen_source_ultrapower_height_l
