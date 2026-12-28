import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.ThickHullGapFiniteParameterShift

/-! # 4.31 Mitchell 项的实际有限输出行布局

从实际有限参数矩阵给出的项输入图出发，在原内部自然数上填充赋值，再在末项
标签的输出坐标更新。图上一致性和更新后的旧行保持均由实际填充、更新方程证明，
不作为额外交接前提。已编译公式在这些真实行上读出原项语义，唯一性继续由原
公式的一阶函数性给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 实际项输入图在 `ω` 上填充，并在末项输出坐标更新；一致性与保行均由构造证明。 -/
theoremₛ js_gap_functional_output_row_layout_l
    {ω source X R u C S T₀ D₀ K term d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    ∃ f g,
      Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω u matrix.length (matrix.graph x) f ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X ∧
      Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) matrix.length (matrix.graph x) f ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f matrix.outputIndex y g ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X ∧
      (∀ i z, Rd_entry_d i z f → i ≠ matrix.outputIndex → Rd_entry_d i z g) := by
  classical
  have graphFn := matrix.graphFn x hx
  obtain_dep ⟨f, hFill, hf⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) graphFn skolem.point
  obtain_dep ⟨g, hUpdate, hg⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hf matrix.outputω hy
  have lengthω : M.MemberSubset matrix.length ω := by
    intro i hi
    exact (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive matrix.length matrix.lengthω i hi
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) matrix.length (matrix.graph x) f := by
    intro i z hi
    constructor
    · intro row
      exact (hFill.2 i z).mpr ⟨lengthω i hi, Or.inl ⟨hi, row⟩⟩
    · intro row
      rcases ((hFill.2 i z).mp row).2 with ⟨_, entry⟩ | ⟨outside, _⟩
      · exact entry
      · exact (outside hi).elim
  have preserve : ∀ i z, Rd_entry_d i z f →
      i ≠ matrix.outputIndex → Rd_entry_d i z g := by
    intro i z row fresh
    exact (hUpdate.2 i z).mpr (Or.inr ⟨fresh, row⟩)
  exact ⟨f, g, hFill, hf, agree, hUpdate, hg, preserve⟩

/-- 第 54 轮的实际有限参数矩阵直接供给上述输出行布局，不另假设输入图或图行。 -/
theoremₛ js_gap_finite_output_row_layout_l
    {ω source X R u C S T₀ D₀ K term P n d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T₀ term P n d sourceModel)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    ∃ matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel,
      ∃ f g,
        Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω u matrix.length (matrix.graph x) f ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X ∧
        Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) matrix.length (matrix.graph x) f ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f matrix.outputIndex y g ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X ∧
        (∀ i z, Rd_entry_d i z f → i ≠ matrix.outputIndex → Rd_entry_d i z g) := by
  classical
  obtain ⟨matrix⟩ := js_gap_finite_parameter_term_matrix_l V hω sourceModel data
  exact ⟨matrix, js_gap_functional_output_row_layout_l V hω sourceModel skolem matrix hx hy⟩

/-- 更新后的赋值精确读到末项输出、候选输入以及全部已编译参数行。 -/
theoremₛ js_gap_finite_output_updated_rows_l
    {ω source X R u C S T₀ D₀ K term P n d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T₀ term P n d sourceModel)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    ∃ (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
      (f g : M.Domain),
      Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω u matrix.length (matrix.graph x) f ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f matrix.outputIndex y g ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X ∧
      Rd_entry_d matrix.outputIndex y g ∧
      Rd_entry_d matrix.zero x g ∧
      ∀ j, Rd_entry_d (matrix.shifted j) (matrix.q j) g := by
  classical
  obtain ⟨matrix, f, g, hFill, hf, agree, hUpdate, hg, preserve⟩ :=
    js_gap_finite_output_row_layout_l V hω sourceModel skolem data hx hy
  have graphFn := matrix.graphFn x hx
  have rowG {i z : M.Domain} (row : Rd_entry_d i z (matrix.graph x))
      (fresh : i ≠ matrix.outputIndex) : Rd_entry_d i z g := by
    have hi := graphFn.input_mem_of_pairMember row
    exact preserve i z ((agree i z hi).mp row) fresh
  have zeroRow : Rd_entry_d matrix.zero x (matrix.graph x) :=
    (matrix.graphRows x hx matrix.zero x).mpr (Or.inl ⟨rfl, rfl⟩)
  have paramRow (j : Fin matrix.arity) :
      Rd_entry_d (matrix.shifted j) (matrix.q j) (matrix.graph x) :=
    (matrix.graphRows x hx (matrix.shifted j) (matrix.q j)).mpr
      (Or.inr ⟨matrix.coords j, matrix.shiftedSucc j, matrix.paramRow j⟩)
  refine ⟨matrix, f, g, hFill, hf, hUpdate, hg, ?_, ?_, ?_⟩
  · exact (hUpdate.2 matrix.outputIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact rowG zeroRow matrix.zeroFresh
  · intro j
    exact rowG (paramRow j) (matrix.paramFresh j)

/-- 真实输出行布局接回已编译末项公式；不接收任何赋值一致性或更新图前提。 -/
theoremₛ js_gap_finite_output_source_read_l
    {ω source X R u C S T₀ D₀ K term P n d : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (data : Js_gap_finite_parameter_term_matrix_d V ω source X R T₀ term P n d sourceModel)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
    ∃ matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel,
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u matrix.code matrix.outputIndex (matrix.graph x) y ↔
      Definitional.Semantics.satisfies Semantics.interpretation
        (js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy)
        matrix.formula := by
  classical
  obtain ⟨matrix, f, g, hFill, hf, hUpdate, hg, hOutput, hZero, hParams⟩ :=
    js_gap_finite_output_updated_rows_l V hω sourceModel skolem data hx hy
  have graphFn := matrix.graphFn x hx
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hgE : M.mem g E := (hE g).mpr hg
  obtain_dep ⟨len, F, root, hCode, hcompile⟩ := matrix.compiled
  let ρ := js_gap_term_source_env V sourceModel matrix.q matrix.hq x y hx hy
  have hρ : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (Fin.cases matrix.outputIndex (Fin.cases matrix.zero matrix.shifted) i)
      (ρ.bound i).val g := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact hOutput
    · exact hZero
    · exact hParams k
  refine ⟨matrix, ?_⟩
  exact (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 matrix.lengthω graphFn hFill hUpdate).trans
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel hCode hE).trans
      (hcompile X R sourceModel.2.1 E hE g hgE ρ hρ))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
