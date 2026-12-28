import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.CoverComparisonCriticalPowerFixing

/-! # Claim 5.6：移动临界点的共同临界迹

两条实际比较腿对同一原子集给出唯一的受限像。两个像可以不同，但它们在原
临界点以下的迹相同。目标模型内的有界分离随后把该迹收集为目标中的集合，
从而给出原临界幂向目标临界幂的单侧包含。这里不固定临界点，也不固定整个幂集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 当临界点被移动时，目标传递性把原临界点本身保留在目标载体中。 -/
theoremₛ js_cover_comparison_moved_critical_point_mem_l
    {ω κMeasure sourceCode targetCode X R Y S f L E t κ κL' : M.Domain}
    (leg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κL') :
    M.mem κ Y := by
  have arrow := leg.elementary_l V source
  have sub := arrow.ordinal_le_l (ZFC.models_zf_l V) hω tx ty source target crit.image crit.ordinal
  have below : M.mem κ κL' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) crit.ordinal crit.ordinal_image with eq | lt | gt
    · exact (crit.moved eq).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) κL' (sub κL' gt)).elim
  exact ty κL' (arrow.1.1.output_mem_of_pairMember crit.image) κ below

/-- 两条实际原比较腿的唯一受限像具有同一原临界迹。唯一性来自实际初等图，
    不要求两个像相等，也不要求临界点的像等于原临界点。 -/
theoremₛ js_cover_comparison_critical_restricted_images_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' B : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κL')
    (rightCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X g κ κR')
    (hB : M.mem B X) (sub : M.MemberSubset B κ) :
    ∃ BL BR, M.mem BL Y ∧ M.mem BR Y ∧
      Rd_entry_d B BL f ∧ Rd_entry_d B BR g ∧
      M.MemberSubset BL κL' ∧ M.MemberSubset BR κR' ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BL)) ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BR)) ∧
      (∀ x, M.mem x κ → (M.mem x BL ↔ M.mem x BR)) ∧
      (∀ CL, Rd_entry_d B CL f → CL = BL) ∧
      (∀ CR, Rd_entry_d B CR g → CR = BR) := by
  obtain_dep ⟨BL, BR, hBLY, hBRY, hBL, hBR, hBLsub, hBRsub,
      hBLslice, hBRslice, hCommon⟩ :=
    js_cover_comparison_critical_atom_slices_l V leftLeg rightLeg hω tx ty source target
      leftCrit rightCrit hB sub
  have leftArrow := leftLeg.elementary_l V source
  have rightArrow := rightLeg.elementary_l V source
  refine ⟨BL, BR, hBLY, hBRY, hBL, hBR, hBLsub, hBRsub,
    hBLslice, hBRslice, hCommon, ?_, ?_⟩
  · intro CL hBCL
    exact leftArrow.1.1.1.2 B CL BL hBCL hBL
  · intro CR hBCR
    exact rightArrow.1.1.1.2 B CR BR hBCR hBR

/-- 目标内的有界分离把两个受限像的共同迹收集为原原子集本身。这是
    `P(κ)^X ⊆ P(κ)^Y` 的有界子集形式；不需要 `B = f(B)` 或 `B = g(B)`。 -/
theoremₛ js_cover_comparison_critical_power_subset_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κL')
    (rightCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X g κ κR')
    (targetTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y S)
    {B : M.Domain} (hB : M.mem B X) (sub : M.MemberSubset B κ) :
    M.mem B Y := by
  obtain_dep ⟨BL, BR, hBLY, hBRY, _, _, _, _, hBLslice, hBRslice, _, _, _⟩ :=
    js_cover_comparison_critical_restricted_images_l V leftLeg rightLeg hω tx ty source target
      leftCrit rightCrit hB sub
  have hκY := js_cover_comparison_moved_critical_point_mem_l V leftLeg hω tx ty
    source target leftCrit
  have separate (A : M.Domain) (hAY : M.mem A Y) :
      ∃ T, M.mem T Y ∧ ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A := by
    let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
    let φ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
    obtain_dep ⟨T, hT, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ty target targetTheory φ
      (by simp only [schema_read, φ]; exact .mem ..) ρ (fun _ => hAY) hκY
    refine ⟨T, hT, fun x => (spec x).trans (and_congr_right fun _ => ?_)⟩
    simp only [schema_eval, φ, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨TL, _, readTL⟩ := separate BL hBLY
  obtain_dep ⟨TR, hTRY, readTR⟩ := separate BR hBRY
  have leftTrace : TL = B := by
    apply V.1.eq_of_same_members TL B
    intro x
    constructor
    · intro hx
      have hxκ := ((readTL x).mp hx).1
      exact (hBLslice x hxκ).mpr ((readTL x).mp hx).2
    · intro hx
      exact (readTL x).mpr ⟨sub x hx, (hBLslice x (sub x hx)).mp hx⟩
  have rightTrace : TR = B := by
    apply V.1.eq_of_same_members TR B
    intro x
    constructor
    · intro hx
      have hxκ := ((readTR x).mp hx).1
      exact (hBRslice x hxκ).mpr ((readTR x).mp hx).2
    · intro hx
      exact (readTR x).mpr ⟨sub x hx, (hBRslice x (sub x hx)).mp hx⟩
  have sameTrace : TL = TR := leftTrace.trans rightTrace.symm
  exact leftTrace ▸ (sameTrace.symm ▸ hTRY)

/-- 给定源、目标临界幂的成员读回，得到同一临界幂的明确单侧包含。 -/
theoremₛ js_cover_comparison_critical_power_inclusion_l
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
    (targetTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y S) :
    ∀ B, M.mem B sourcePower → M.mem B targetPower := by
  intro B hB
  obtain_dep ⟨hBX, hBκ⟩ := (sourcePowerRead B).mp hB
  have hBY := js_cover_comparison_critical_power_subset_l V leftLeg rightLeg hω tx ty
    source target leftCrit rightCrit targetTheory hBX hBκ
  exact (targetPowerRead B).mpr ⟨hBY, hBκ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
