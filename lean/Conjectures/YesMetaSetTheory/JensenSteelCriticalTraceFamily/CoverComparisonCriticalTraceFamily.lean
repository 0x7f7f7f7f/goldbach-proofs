import Conjectures.YesMetaSetTheory.JensenSteelCriticalTraceFamily.CoverComparisonCommonCriticalTrace

/-! # Claim 5.6：目标内实际受限像族的共同临界迹

先把目标内给定像族统一化为“像到其原临界点以下切片”的实际函数图，再收集
该函数图的精确值域。切片条件由目标模型自身的有界分离读取；统一化与值域
收集也分别在目标模型内完成。最后的幂比较只消费这个实际迹函数和迹族。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 对目标内的实际受限像集族，先在目标内统一化出精确临界迹函数，再收集其
    精确值域。这里不把逐点分离的存在性当作族构造：最终返回的单个函数图
    和单个迹族都属于目标模型。 -/
theoremₛ js_cover_comparison_critical_trace_family_l
    {ω targetCode Y S κ imageFamily targetPower : M.Domain}
    (hω : M.IsOmega ω) (ty : M.TransitiveSet Y)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (targetTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y S)
    (hκY : M.mem κ Y)
    (hImageFamilyY : M.mem imageFamily Y)
    (hTargetPowerY : M.mem targetPower Y)
    (targetPowerRead : ∀ A, M.mem A targetPower ↔
      M.mem A Y ∧ M.MemberSubset A κ) :
    ∃ traceMap traceFamily,
      M.mem traceMap Y ∧ M.mem traceFamily Y ∧
      Fn0_d imageFamily targetPower traceMap ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) traceFamily traceMap ∧
      (∀ A T, M.mem A imageFamily →
        (Rd_entry_d A T traceMap ↔
          M.MemberSubset T κ ∧
          ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A)) ∧
      (∀ T, M.mem T traceFamily ↔
        ∃ A, M.mem A imageFamily ∧
          M.MemberSubset T κ ∧
          ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A) := by
  classical
  have separate (A : M.Domain) (hAY : M.mem A Y) :
      ∃ T, M.mem T Y ∧
        ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A := by
    let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
    let ψ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
    obtain_dep ⟨T, hTY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ty target targetTheory ψ
      (by simp only [schema_read, ψ]; exact .mem ..) ρ (fun _ => hAY) hκY
    refine ⟨T, hTY, fun x => (spec x).trans (and_congr_right fun _ => ?_)⟩
    simp only [schema_eval, ψ, Formula.satisfies_mem_iff]
    rfl
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .conj
      (Formula.forallMem (.bound 0) (.mem .newest (.bound 3)))
      (Formula.forallMem (.bound 2) (.conj
        (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
        (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 1))))) }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .conj (.forallMem _ (.mem ..))
      (.forallMem _ (.conj (.imp (.mem ..) (.mem ..)) (.imp (.mem ..) (.mem ..))))
  have traceRead (A T : M.Domain) :
      φ.denote ρ A T ↔
        M.MemberSubset T κ ∧
        ∀ x, M.mem x κ → (M.mem x T ↔ M.mem x A) := by
    rw [BinarySchema.denote_iff]
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff]
    constructor
    · rintro ⟨hTκ, same⟩
      exact ⟨hTκ, fun x hx => ⟨(same x hx).1, (same x hx).2⟩⟩
    · rintro ⟨hTκ, same⟩
      exact ⟨hTκ, fun x hx => ⟨(same x hx).mp, (same x hx).mpr⟩⟩
  have traceFull (A T : M.Domain)
      (hTκ : M.MemberSubset T κ)
      (hread : ∀ x, M.mem x κ → (M.mem x T ↔ M.mem x A)) :
      ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A := by
    intro x
    constructor
    · intro hxT
      exact ⟨hTκ x hxT, (hread x (hTκ x hxT)).mp hxT⟩
    · rintro ⟨hxκ, hxA⟩
      exact (hread x hxκ).mpr hxA
  have total (A : M.Domain) (hAF : M.mem A imageFamily) :
      ∃ T, M.mem T targetPower ∧ φ.denote ρ A T := by
    have hAY : M.mem A Y := ty imageFamily hImageFamilyY A hAF
    obtain_dep ⟨T, hTY, readT⟩ := separate A hAY
    have hTκ : M.MemberSubset T κ := fun x hx => ((readT x).mp hx).1
    refine ⟨T, (targetPowerRead T).mpr ⟨hTY, hTκ⟩, (traceRead A T).mpr ⟨hTκ, ?_⟩⟩
    intro x hxκ
    constructor
    · intro hxT
      exact ((readT x).mp hxT).2
    · intro hxA
      exact (readT x).mpr ⟨hxκ, hxA⟩
  obtain_dep ⟨traceMap, hTraceMapY, traceFn, traceSat⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω ty target targetTheory φ hd ρ
      (fun _ => hκY) hImageFamilyY hTargetPowerY total
  have traceMapRead (A T : M.Domain) (hAF : M.mem A imageFamily) :
      Rd_entry_d A T traceMap ↔
        M.MemberSubset T κ ∧
        ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A := by
    constructor
    · intro hAT
      have hspec := (traceRead A T).mp (traceSat A T hAT)
      exact ⟨hspec.1, traceFull A T hspec.1 hspec.2⟩
    · rintro ⟨hTκ, hread⟩
      obtain_dep ⟨U, _, hAU⟩ := traceFn.2.1 A hAF
      have hUspec := (traceRead A U).mp (traceSat A U hAU)
      have hUfull := traceFull A U hUspec.1 hUspec.2
      have eq : U = T := V.1.eq_of_same_members U T
        (fun x => (hUfull x).trans (hread x).symm)
      exact eq ▸ hAU
  obtain_dep ⟨traceFamily, hTraceFamilyY, traceRange⟩ :=
    sc_range_source_l (ZFC.models_zf_l V) hω ty target targetTheory hTraceMapY
  have traceFamilyRead (T : M.Domain) :
      M.mem T traceFamily ↔
        ∃ A, M.mem A imageFamily ∧
          M.MemberSubset T κ ∧
          ∀ x, M.mem x T ↔ M.mem x κ ∧ M.mem x A := by
    refine (traceRange T).trans ?_
    constructor
    · rintro ⟨A, hAT⟩
      have hAF : M.mem A imageFamily := (traceFn.bound_l hAT).1
      exact ⟨A, hAF, (traceMapRead A T hAF).mp hAT⟩
    · rintro ⟨A, hAF, hspec⟩
      exact ⟨A, (traceMapRead A T hAF).mpr hspec⟩
  exact ⟨traceMap, traceFamily, hTraceMapY, hTraceFamilyY, traceFn,
    traceRange, traceMapRead, traceFamilyRead⟩

/-- 实际临界幂比较直接消费上一构造：给定目标内像族对左右实际腿像的读回，
    统一化迹函数给每个像一个目标内切片；两条腿的临界切片性质证明左右两个
    切片都等于原原子集，因而原原子集属于目标临界幂。 -/
theoremₛ js_cover_comparison_critical_power_inclusion_from_image_family_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' sourcePower targetPower imageFamily : M.Domain}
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
    (hImageFamilyY : M.mem imageFamily Y)
    (hTargetPowerY : M.mem targetPower Y)
    (imageRead : ∀ B, M.mem B sourcePower →
      ∃ AL AR, M.mem AL imageFamily ∧ M.mem AR imageFamily ∧
        Rd_entry_d B AL f ∧ Rd_entry_d B AR g) :
    ∀ B, M.mem B sourcePower → M.mem B targetPower := by
  have hκY := js_cover_comparison_moved_critical_point_mem_l V leftLeg hω tx ty
    source target leftCrit
  obtain ⟨traceMap, traceFamily, _, _, traceFn, traceRange, traceMapRead, traceFamilyRead⟩ :=
    js_cover_comparison_critical_trace_family_l V hω ty target targetTheory hκY
      hImageFamilyY hTargetPowerY targetPowerRead
  intro B hBP
  obtain_dep ⟨hBX, hBκ⟩ := (sourcePowerRead B).mp hBP
  obtain_dep ⟨AL, AR, hALF, hARF, hALf, hARg⟩ := imageRead B hBP
  obtain_dep ⟨BL, BR, hBLY, hBRY, hBLf, hBRg, _, _, hBLslice, hBRslice,
      _, hLeftUnique, hRightUnique⟩ :=
    js_cover_comparison_critical_restricted_images_l V leftLeg rightLeg hω tx ty
      source target leftCrit rightCrit hBX hBκ
  have leftEq : AL = BL := hLeftUnique AL hALf
  have rightEq : AR = BR := hRightUnique AR hARg
  obtain ⟨TL, _, hBTL⟩ := traceFn.2.1 AL hALF
  obtain ⟨TR, _, hBTR⟩ := traceFn.2.1 AR hARF
  have leftSpec := (traceMapRead AL TL hALF).mp hBTL
  have rightSpec := (traceMapRead AR TR hARF).mp hBTR
  have leftTrace : TL = B := by
    apply V.1.eq_of_same_members TL B
    intro x
    constructor
    · intro hxTL
      have hxκ := leftSpec.1 x hxTL
      have hxAL := ((leftSpec.2 x).mp hxTL).2
      exact (hBLslice x hxκ).mpr (leftEq ▸ hxAL)
    · intro hxB
      have hxκ := hBκ x hxB
      have hxBL := (hBLslice x hxκ).mp hxB
      exact (leftSpec.2 x).mpr ⟨hxκ, leftEq.symm ▸ hxBL⟩
  have rightTrace : TR = B := by
    apply V.1.eq_of_same_members TR B
    intro x
    constructor
    · intro hxTR
      have hxκ := rightSpec.1 x hxTR
      have hxAR := ((rightSpec.2 x).mp hxTR).2
      exact (hBRslice x hxκ).mpr (rightEq ▸ hxAR)
    · intro hxB
      have hxκ := hBκ x hxB
      have hxBR := (hBRslice x hxκ).mp hxB
      exact (rightSpec.2 x).mpr ⟨hxκ, rightEq.symm ▸ hxBR⟩
  have commonTrace : TL = TR := leftTrace.trans rightTrace.symm
  have hTLFamily : M.mem TL traceFamily :=
    (traceFamilyRead TL).mpr ⟨AL, hALF, leftSpec⟩
  have hTRFamily : M.mem TR traceFamily :=
    by
      rw [← commonTrace]
      exact hTLFamily
  have hBInFamily : M.mem B traceFamily :=
    rightTrace ▸ hTRFamily
  obtain_dep ⟨A, hAB⟩ := (traceRange B).mp hBInFamily
  have hBPower : M.mem B targetPower := (traceFn.bound_l hAB).2
  exact (targetPowerRead B).mpr ⟨((targetPowerRead B).mp hBPower).1, hBκ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
