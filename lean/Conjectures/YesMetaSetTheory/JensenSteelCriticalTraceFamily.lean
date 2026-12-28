import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily.CoverComparisonCriticalTraceFamily

theorem Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  ∀ {ω targetCode Y S κ imageFamily targetPower : M.Domain}
    (hω : M.IsOmega ω) (ty : M.TransitiveSet Y)
    (target : YesMetaZFC.SetTheory.Internal.Smem_d I targetCode Y S)
    (targetTheory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y S)
    (hκY : M.mem κ Y)
    (hImageFamilyY : M.mem imageFamily Y)
    (hTargetPowerY : M.mem targetPower Y)
    (targetPowerRead : ∀ A, M.mem A targetPower ↔
      M.mem A Y ∧ M.MemberSubset A κ),
    ∃ traceMap traceFamily,
      M.mem traceMap Y ∧ M.mem traceFamily Y ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d imageFamily targetPower traceMap ∧
      M.IsRangeOf I traceFamily traceMap ∧
      (∀ A T, M.mem A imageFamily →
        (Row A T traceMap ↔
          M.MemberSubset T κ ∧
          ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A)) ∧
      (∀ T, M.mem T traceFamily ↔
        ∃ A, M.mem A imageFamily ∧
          M.MemberSubset T κ ∧
          ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_critical_trace_family_l
