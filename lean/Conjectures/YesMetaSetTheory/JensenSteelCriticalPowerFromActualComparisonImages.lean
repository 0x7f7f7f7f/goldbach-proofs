import Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily.CoverComparisonCriticalTraceFamily
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelCriticalPowerFromActualComparisonImages.CoverComparisonInternalComparisonImages

theorem Conjectures.YesMetaSetTheory.JensenSteelCriticalPowerFromActualComparisonImages :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  ∀ {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' sourcePower targetPower : M.Domain}
    (leftLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I targetCode Y S)
    (leftCrit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ κL')
    (rightCrit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X g κ κR')
    (sourcePowerRead : ∀ A, M.mem A sourcePower ↔
      M.mem A X ∧ M.MemberSubset A κ)
    (targetPowerRead : ∀ A, M.mem A targetPower ↔
      M.mem A Y ∧ M.MemberSubset A κ)
    (targetTheory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y S)
    (hSourcePowerX : M.mem sourcePower X)
    (hTargetPowerY : M.mem targetPower Y),
    ∀ B, M.mem B sourcePower → M.mem B targetPower := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_critical_power_inclusion_actual_image_family_l
