import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapTermDefinability
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax

/-! # 4.31 Mitchell 见证的实际有限参数成员公式

本模块不把分离所得的关系集当作旧壳元素，也不使用要求对任意赋值都正确的
`Js_gap_member_formula_code_d`。公式码只在 `Js_gap_formula_params_d` 给出的
实际固定赋值上构造：原下界、上界分别从坐标 `n`、`next` 读回，新鲜坐标
`index` 写入变元。原子成员指令的满足引理与更新赋值的旧行保持性共同证明
参数读回不受写入干扰。

消费者先把原有限参数图扩张成旧壳赋值，再调用现有内部 Tarski–Vaught
见证接口，得到旧壳中仍属于原下界的元素。完整 Mitchell 关系中的司寇伦项
图部分仍需另行接入；本文件只交付已经闭合的参数保留原子成员步骤。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 从实际固定赋值的坐标 `parameterIndex` 读取集合参数 `A`，在新鲜坐标
`index` 写入变元 `x` 的原子成员公式码。 -/
theoremₛ js_gap_parameterized_atomic_member_code_l
    {ω source X R C J parameterIndex A s bound index : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (hullSubset : M.MemberSubset J X)
    (parameterIndexω : M.mem parameterIndex ω)
    (parameterIndexBound : M.mem parameterIndex bound)
    (parameterRow : Rd_entry_d parameterIndex A s)
    (parameterIndexFresh : parameterIndex ≠ index)
    (indexFresh : M.mem bound index) (indexω : M.mem index ω) :
    ∃ formula, M.mem formula C ∧
      ∀ f, Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J →
        ∀ x g, M.mem x X → Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f index x g →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔ M.mem x A) := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ root, empty := ⟪∅[M]⟫
  have emptyProgram : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω root root :=
    ⟨num_mem_l (ZFC.models_zf_l V).1 hω (show Num_d 0 root from empty),
      Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty,
      fun _ _ ⟨p, _, hp⟩ => (empty p hp).elim⟩
  obtain_dep ⟨length, program, hroot, hrel⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω emptyProgram indexω parameterIndexω
  obtain_dep ⟨formula, hFormulaPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total program root
  have hFormula : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω formula length program root :=
    ⟨hFormulaPair, hroot.program, hroot.root⟩
  have hFormulaC : M.mem formula C :=
    (codes formula).mpr ⟨length, program, root, hFormula⟩
  refine ⟨formula, hFormulaC, ?_⟩
  intro f agree hf x g hx hg
  have hgX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X :=
    hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) indexω hx
  have hgE : M.mem g E := (hE g).mpr hgX
  have parameterRowF : Rd_entry_d parameterIndex A f :=
    (agree parameterIndex A parameterIndexBound).mp parameterRow
  have parameterRowG : Rd_entry_d parameterIndex A g :=
    (hg.2 parameterIndex A).mpr (Or.inr ⟨parameterIndexFresh, parameterRowF⟩)
  have variableRow : Rd_entry_d index x g :=
    (hg.2 index x).mpr (Or.inl ⟨rfl, rfl⟩)
  have hAX := hgX.output_mem_of_pairMember parameterRowG
  have hsat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E program length root g ↔ M.mem x A := by
    exact (hrel X R E g x A hE hgE variableRow parameterRowG).trans
      ((sourceModel.2 x A).trans ⟨fun h => h.2.2, fun h => ⟨hx, hAX, h⟩⟩)
  have hdecode : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E program length root g :=
    satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hFormula hE
  exact hdecode.trans hsat

/-- 原有限参数布局中的下界和上界分别给出参数保留的成员公式码。
两个新鲜性证明都只使用 `bound < index`，不增加任何集合归属假设。 -/
theoremₛ js_gap_formula_bounds_member_code_l
    {ω source X R C J n d lower upper s bound index : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω)
    (layout : Js_gap_formula_params_d n d lower upper s bound)
    (indexFresh : M.mem bound index) (indexω : M.mem index ω) :
    (∃ formula, M.mem formula C ∧
      ∀ f, Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J →
        ∀ x g, M.mem x X → Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f index x g →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔ M.mem x lower)) ∧
    (∃ formula, M.mem formula C ∧
      ∀ f, Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J →
        ∀ x g, M.mem x X → Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f index x g →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔ M.mem x upper)) := by
  obtain_dep ⟨next, hNext, hBound, hrows⟩ := layout
  have boundω : M.mem bound ω :=
    (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive index indexω bound indexFresh
  have nextBound : M.mem next bound := hBound.predecessor_mem
  have nextω : M.mem next ω :=
    (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive bound boundω next nextBound
  have boundOrdinal : M.IsOrdinal bound := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound boundω
  have nextOrdinal : M.IsOrdinal next := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) next nextω
  have nOrdinal : M.IsOrdinal n := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hnω
  have nNext : M.mem n next := hNext.predecessor_mem
  have nBound : M.mem n bound := boundOrdinal.transitive next nextBound n nNext
  have nFresh : n ≠ index := by
    intro hEq
    have boundN : M.mem bound n := by simpa only [hEq] using indexFresh
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) n (nOrdinal.transitive bound boundN n nBound)
  have nextFresh : next ≠ index := by
    intro hEq
    have boundNext : M.mem bound next := by simpa only [hEq] using indexFresh
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) next
      (nextOrdinal.transitive bound boundNext next nextBound)
  have lowerRow : Rd_entry_d n lower s :=
    (hrows n lower).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have upperRow : Rd_entry_d next upper s :=
    (hrows next upper).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact ⟨
    js_gap_parameterized_atomic_member_code_l V hω sourceModel codes hullSubset
      hnω nBound lowerRow nFresh indexFresh indexω,
    js_gap_parameterized_atomic_member_code_l V hω sourceModel codes hullSubset
      nextω nextBound upperRow nextFresh indexFresh indexω⟩

/-- 真实参数关系 `x ∈ lower` 接入现有内部 Tarski–Vaught 见证接口。 -/
theoremₛ js_gap_parameterized_lower_witness_of_tv_l
    {ω source X R C J n d lower upper s bound index c : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω)
    (layout : Js_gap_formula_params_d n d lower upper s bound)
    (indexFresh : M.mem bound index) (indexω : M.mem index ω)
    (f : M.Domain) (agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J)
    (hcX : M.mem c X) (hcLower : M.mem c lower) :
    ∃ e, M.mem e J ∧ M.mem e lower := by
  obtain_dep ⟨lowerCode, _⟩ :=
    js_gap_formula_bounds_member_code_l V hω sourceModel codes hullSubset
      hnω layout indexFresh indexω
  obtain_dep ⟨formula, hFormula, denotes⟩ := lowerCode
  obtain_dep ⟨g, hg, _⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) indexω hcX
  have hcSat : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g :=
    (denotes f agree hf c g hcX hg).mpr hcLower
  obtain_dep ⟨e, h, heJ, heUpdate, heSat⟩ :=
    tv formula index f hFormula indexω hf ⟨c, g, hcX, hg, hcSat⟩
  have heLower : M.mem e lower :=
    (denotes f agree hf e h (hullSubset e heJ) heUpdate).mp heSat
  exact ⟨e, heJ, heLower⟩

/-- 原有限标准形产生的有限参数图经旧壳赋值扩张后，直接供给上述 TV
消费者；不要求参数图、原运算图或分离关系集本身属于旧壳。 -/
theoremₛ js_gap_parameterized_lower_witness_of_finite_tv_l
    {ω source X R C J n P d lower upper c : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω) (params : Fn0_d n P d)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (hcX : M.mem c X) (hcLower : M.mem c lower) :
    ∃ e, M.mem e J ∧ M.mem e lower := by
  obtain_dep ⟨s, bound, index, f, layout, _, indexFresh, indexω, hf, agree⟩ :=
    js_gap_formula_assignment_l V hω hnω params paramsJ hLowerJ hUpperJ
  exact js_gap_parameterized_lower_witness_of_tv_l V hω sourceModel codes
    tv hullSubset hnω layout indexFresh indexω f agree hf hcX hcLower

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
