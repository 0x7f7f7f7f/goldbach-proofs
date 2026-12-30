import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapDerivedExtenderMeasures
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 4.31 的有限支撑导出测度

先把一元壳覆盖升级为实际有限幂覆盖，再用同一个逆坍塌在指定的有限元
空间上定义测度。固定低元组给出精确的支持集回读，任意像内支撑使用补集转移。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 在指定的 `n` 元有限幂空间上，用实际逆坍塌定义测度。`fixedLow` 是
    低元组的逐点固定性；`complements` 是 `P(D)^W` 的布尔闭包，而不是
    任意元数壳迹。 -/
theoremₛ js_thick_hull_derived_finite_power_filter_l
    {ω ν K X R K' B R' c d n D D' P t j hull Fc : M.Domain}
    (hω : M.IsOmega ω)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (sourceMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (targetMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (hν : M.IsOrdinal ν) (inside : M.MemberSubset B X)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (hn : M.mem n ω) (space : Ep_space_d ν n D) (hDX : M.mem D X)
    (hP : ∀ A, M.mem A P ↔ M.mem A X ∧ M.MemberSubset A D)
    (complements : ∀ A, M.mem A P → ∃ B, M.mem B P ∧
      ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A)
    (hD' : Rd_entry_d D D' j) (htD' : M.mem t D')
    (fixedLow : ∀ a, Fn0_d n ν a → Rd_entry_d a a j) :
    ∃ U,
      (∀ A, M.mem A U ↔ M.mem A P ∧
        ∃ A', Rd_entry_d A A' j ∧ M.mem t A') ∧
      (Fn0_d n ν t → ∀ A, M.mem A P → (M.mem A U ↔ M.mem t A)) ∧
      M.mem D U ∧
      (∀ A, M.mem A P → ∃ B, M.mem B P ∧
        (∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) ∧
        (M.mem A U ↔ ¬ M.mem B U)) := by
  have cover (A : M.Domain) (hAX : M.mem A X) (hAν : M.MemberSubset A ν) : M.mem A B := by
    obtain_dep ⟨pre, _, hCollapse⟩ := hullProperty A hAX hAν
    exact (collapse.function.bound_l hCollapse).2
  have finiteCover : Ea_subset_d ω ν X B :=
    ea_subset_cover_l (ZFC.models_zf_l V) source target hν cover (fun _ _ _ _ _ _ hA => inside _ hA)
  have hDP : M.mem D P := (hP D).mpr ⟨hDX, fun _ h => h⟩
  have image (A : M.Domain) (hAP : M.mem A P) : ∃ A', Rd_entry_d A A' j := by
    have hA := (hP A).mp hAP
    have hAB := finiteCover n D A hn space hA.2 hA.1
    obtain_dep ⟨A', _, hA'⟩ := map.1.1.2.2 A hAB
    exact ⟨A', hA'⟩
  obtainₛ U, readU := ⟪A ∈ P | ∃ A', rd_entry0_sat_l(A, A', j) ∧ t ∈ A'⟫ via (ZFC.models_zf_l V)
  have readFilter (A : M.Domain) :
      M.mem A U ↔ M.mem A P ∧ ∃ A', Rd_entry_d A A' j ∧ M.mem t A' := by
    constructor
    · intro hAU
      obtain_dep ⟨hAP, htest⟩ := (readU A).mp hAU
      exact ⟨hAP, htest⟩
    · rintro ⟨hAP, htest⟩
      exact (readU A).mpr ⟨hAP, htest⟩
  have readImage (A A' : M.Domain) (hAP : M.mem A P) (hA' : Rd_entry_d A A' j) :
      M.mem A U ↔ M.mem t A' := by
    constructor
    · intro hAU
      obtain_dep ⟨_, T, hT, htT⟩ := (readFilter A).mp hAU
      exact (map.1.1.1.2 A T A' hT hA') ▸ htT
    · intro htA'
      exact (readFilter A).mpr ⟨hAP, A', hA', htA'⟩
  have readback (ht : Fn0_d n ν t) (A : M.Domain) (hAP : M.mem A P) : M.mem A U ↔ M.mem t A := by
    constructor
    · intro hAU
      obtain_dep ⟨_hAP, A', hAA', htA'⟩ := (readFilter A).mp hAU
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω targetMem sourceMem map (fixedLow t ht) hAA').mpr htA'
    · intro htA
      obtain_dep ⟨A', hAA'⟩ := image A hAP
      exact (readFilter A).mpr ⟨hAP, A', hAA',
        (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω targetMem sourceMem map (fixedLow t ht) hAA').mp htA⟩
  have hDU : M.mem D U := (readImage D D' hDP hD').mpr htD'
  have ultrafilter (A : M.Domain) (hAP : M.mem A P) : ∃ B, M.mem B P ∧
      (∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) ∧
      (M.mem A U ↔ ¬ M.mem B U) := by
    obtain_dep ⟨C, hCP, readC⟩ := complements A hAP
    obtain_dep ⟨A', hAA'⟩ := image A hAP
    obtain_dep ⟨C', hCC'⟩ := image C hCP
    have difference := js_thick_hull_smap_difference_l V hω target.transitive source.transitive
      targetMem sourceMem map readC hAA' hCC' hD'
    have tC' : M.mem t C' ↔ ¬ M.mem t A' :=
      ⟨fun htC' => ((difference t).mp htC').2,
       fun htA' => (difference t).mpr ⟨htD', htA'⟩⟩
    have readA := readImage A A' hAP hAA'
    have readC' := readImage C C' hCP hCC'
    refine ⟨C, hCP, readC, ?_⟩
    constructor
    · intro au cu
      exact (tC'.mp (readC'.mp cu)) (readA.mp au)
    · intro notCU
      apply readA.mpr
      apply Classical.byContradiction
      intro notA'
      exact notCU (readC'.mpr (tC'.mpr notA'))
  exact ⟨U, readFilter, readback, hDU, ultrafilter⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
