import Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily.CoverComparisonCriticalTraceFamily

/-! # Claim 5.6：由源临界幂内部构造实际比较像族

源模型包含其完整临界幂时，两条原比较腿分别运输这个幂的集合码。目标模型把
两个像幂配对后取并，得到同一个实际像族；保隶属关系证明每个原子集的左右像
都属于该族。最终幂包含直接消费既有的目标内共同临界迹消费者。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 在共同目标模型内构造同时涵盖左右实际腿像的单一像族。 -/
theoremₛ js_cover_comparison_actual_image_family_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      sourcePower : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (targetTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y S)
    (hSourcePowerX : M.mem sourcePower X) :
    ∃ imageFamily, M.mem imageFamily Y ∧
      ∀ B, M.mem B sourcePower →
        ∃ AL AR, M.mem AL imageFamily ∧ M.mem AR imageFamily ∧
          Rd_entry_d B AL f ∧ Rd_entry_d B AR g := by
  have leftArrow := leftLeg.elementary_l V source
  have rightArrow := rightLeg.elementary_l V source
  obtain_dep ⟨leftPower, hLeftPowerY, hLeftPower⟩ :=
    leftArrow.1.1.2.2 sourcePower hSourcePowerX
  obtain_dep ⟨rightPower, hRightPowerY, hRightPower⟩ :=
    rightArrow.1.1.2.2 sourcePower hSourcePowerX
  obtain_dep ⟨powerPair, hPowerPairY, powerPairRead⟩ :=
    (targetTheory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) ty target).pair
      leftPower rightPower hLeftPowerY hRightPowerY
  obtain_dep ⟨imageFamily, hImageFamilyY, imageFamilyRead⟩ :=
    (targetTheory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) ty target).union powerPair hPowerPairY
  refine ⟨imageFamily, hImageFamilyY, ?_⟩
  intro B hB
  have hBX : M.mem B X := tx sourcePower hSourcePowerX B hB
  obtain_dep ⟨BL, _, hBLf⟩ := leftArrow.1.1.2.2 B hBX
  obtain_dep ⟨BR, _, hBRg⟩ := rightArrow.1.1.2.2 B hBX
  have hBLPower : M.mem BL leftPower :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω source target leftArrow hBLf hLeftPower).mp hB
  have hBRPower : M.mem BR rightPower :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω source target rightArrow hBRg hRightPower).mp hB
  have hBLFamily : M.mem BL imageFamily :=
    (imageFamilyRead BL).mpr
      ⟨leftPower, (powerPairRead leftPower).mpr (Or.inl rfl), hBLPower⟩
  have hBRFamily : M.mem BR imageFamily :=
    (imageFamilyRead BR).mpr
      ⟨rightPower, (powerPairRead rightPower).mpr (Or.inr rfl), hBRPower⟩
  exact ⟨BL, BR, hBLFamily, hBRFamily, hBLf, hBRg⟩

/-- 不再独立输入像族：源临界幂沿两条实际腿运输，其目标内配对并集给出
    既有共同临界迹消费者所需的全部左右像成员读回。 -/
theoremₛ js_cover_comparison_critical_power_inclusion_actual_image_family_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' sourcePower targetPower : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κL')
    (rightCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X g κ κR')
    (sourcePowerRead : ∀ A, M.mem A sourcePower ↔
      M.mem A X ∧ M.MemberSubset A κ)
    (targetPowerRead : ∀ A, M.mem A targetPower ↔
      M.mem A Y ∧ M.MemberSubset A κ)
    (targetTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y S)
    (hSourcePowerX : M.mem sourcePower X)
    (hTargetPowerY : M.mem targetPower Y) :
    ∀ B, M.mem B sourcePower → M.mem B targetPower := by
  obtain ⟨imageFamily, hImageFamilyY, imageRead⟩ :=
    js_cover_comparison_actual_image_family_l V leftLeg rightLeg hω tx ty source target
      targetTheory hSourcePowerX
  exact js_cover_comparison_critical_power_inclusion_from_image_family_l V leftLeg rightLeg
    hω tx ty source target leftCrit rightCrit sourcePowerRead targetPowerRead targetTheory
    hImageFamilyY hTargetPowerY imageRead

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
