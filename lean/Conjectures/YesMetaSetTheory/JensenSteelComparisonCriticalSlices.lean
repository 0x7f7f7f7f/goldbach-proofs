import Conjectures.YesMetaSetTheory.JensenSteelComparisonMeasureReadback.CoverComparisonComponent
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCriticalSlices.CoverComparisonCriticalPowerFixing

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonCriticalSlices :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  ∀ {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' B : M.Domain}
    (leftLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I targetCode Y S)
    (leftCrit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ κL')
    (rightCrit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X g κ κR')
    (hB : M.mem B X) (sub : M.MemberSubset B κ),
    ∃ BL BR, M.mem BL Y ∧ M.mem BR Y ∧
      Row B BL f ∧ Row B BR g ∧
      M.MemberSubset BL κL' ∧ M.MemberSubset BR κR' ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BL)) ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BR)) ∧
      (∀ x, M.mem x κ → (M.mem x BL ↔ M.mem x BR)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_critical_atom_slices_l
