import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapParameterizedFormula

/-! # 4.31 Mitchell 项值的固定参数投影分支

本模块选取有限参数图的一个真实坐标 `j`，令 `p` 为该行的实际纵投影。
具体分支固定每个输入所用的原运算图码；同一码上的输出唯一性由运算图的
函数性推出，不作为额外前提。内部程序依次读取 `x ∈ lower`、`witness = p`、
`lower ∈ witness` 和 `witness ∈ upper`，因此存在指令在同一赋值上精确读回
`x ∈ lower ∧ lower ∈ p ∧ p ∈ upper`，并与完整 Mitchell 关系等价。原运算图
只以函数图使用，不要求它或参数图属于旧壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 固定坐标 `j` 的真实纵投影，以及每个输入固定的原运算图码。 -/
def Js_gap_projection_term_branch_d
    (ω T K term d X j p : M.Domain) : Prop :=
  Rd_entry_d j p d ∧
  ∀ x, M.mem x X →
    ∃ code, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d p code ∧
      ∀ code' y, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d y code' → code' = code

/-- 固定参数投影分支在旧壳赋值上读出的精确顺序关系。 -/
def Js_gap_projection_order_relation_d
    (lower upper p x : M.Domain) : Prop :=
  M.mem x lower ∧ M.mem lower p ∧ M.mem p upper

/-- 同一真实项值行上的输出唯一性由原运算图的函数性直接给出。 -/
theoremₛ js_gap_term_row_same_code_output_unique_l
    {ω T K D X term e d y z code : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hy : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term e d y code)
    (hz : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term e d z code) : y = z := by
  exact graph.1.2 code y z (js_gap_term_row_output_l V hy)
    (js_gap_term_row_output_l V hz)

/-- 分支项值的真实行，以及同一运算图码上的输出唯一性。 -/
theoremₛ js_gap_projection_branch_row_l
    {ω T K D X term d j p x : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hx : M.mem x X) :
    ∃ code, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d p code ∧
      ∀ y, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d y code → y = p := by
  obtain_dep ⟨code, row, _⟩ := branch.2 x hx
  exact ⟨code, row, fun y hy =>
    js_gap_term_row_same_code_output_unique_l V graph hy row⟩

/-- 固定运算码分支中，任何原项值都等于选定的参数投影。 -/
theoremₛ js_gap_projection_branch_value_eq_l
    {ω T K D X term d j p x y : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hx : M.mem x X)
    (hvalue : Js_gap_term_value_d V ω T K term x d y) : y = p := by
  obtain_dep ⟨code, row, hcode⟩ := branch.2 x hx
  obtain_dep ⟨code', row'⟩ := (js_gap_term_value_iff_row_l V).mp hvalue
  have hcode' : code' = code := hcode code' y row'
  subst code'
  exact js_gap_term_row_same_code_output_unique_l V graph row' row

/-- 分支中的真实输出行自动给出参数投影属于载体。 -/
theoremₛ js_gap_projection_branch_value_mem_l
    {ω T K D X term d j p x : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hx : M.mem x X) : M.mem p X := by
  obtain_dep ⟨code, row, _⟩ := js_gap_projection_branch_row_l V graph branch hx
  exact graph.output_mem_of_pairMember (js_gap_term_row_output_l V row)

/-- 投影分支的顺序合取通过真实项值行释放完整 Mitchell 见证。 -/
theoremₛ js_gap_projection_branch_mitchell_l
    {ω T K term d X j p lower upper x : M.Domain}
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hx : M.mem x X)
    (horder : Js_gap_projection_order_relation_d lower upper p x) :
    Js_gap_skolem_relation_d V ω T K term d lower upper x := by
  obtain_dep ⟨hxLower, hLowerP, hpUpper⟩ := horder
  obtain_dep ⟨code, row, _⟩ := branch.2 x hx
  exact ⟨hxLower, p, (js_gap_term_value_iff_row_l V).mpr ⟨code, row⟩,
    hLowerP, hpUpper⟩

/-- 固定运算码分支的顺序合取与完整 Mitchell 关系等价。 -/
theoremₛ js_gap_projection_branch_relation_iff_l
    {ω T K D X term d j p lower upper x : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hx : M.mem x X) :
    Js_gap_projection_order_relation_d lower upper p x ↔
      Js_gap_skolem_relation_d V ω T K term d lower upper x := by
  constructor
  · exact js_gap_projection_branch_mitchell_l V branch hx
  · rintro ⟨hxLower, y, hvalue, hLowerY, hyUpper⟩
    have hyp : y = p := js_gap_projection_branch_value_eq_l V graph branch hx hvalue
    subst y
    exact ⟨hxLower, hLowerY, hyUpper⟩

/-- 四个合法原子指令组成的固定参数投影程序。 -/
theoremₛ js_gap_projection_order_atomic_program_l
    {ω source X R lower upper n next index witnessIndex j p : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (hnω : M.mem n ω) (hnextω : M.mem next ω)
    (hindexω : M.mem index ω) (hwitnessω : M.mem witnessIndex ω)
    (hjω : M.mem j ω) :
    ∃ length program root,
      Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω length program ∧ M.mem root length ∧
      ∀ E, M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X → ∀ f, M.mem f E →
        ∀ x y, Rd_entry_d index x f → Rd_entry_d witnessIndex y f →
          Rd_entry_d n lower f → Rd_entry_d next upper f →
          Rd_entry_d j p f →
          (Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E program length root f ↔
            M.mem x lower ∧ y = p ∧ M.mem lower y ∧ M.mem y upper) := by
  obtainₛ emptyRoot, empty := ⟪∅[M]⟫
  have emptyProgram : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω emptyRoot emptyRoot :=
    ⟨num_mem_l (ZFC.models_zf_l V).1 hω (show Num_d 0 emptyRoot from empty),
      Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) empty,
      fun _ _ ⟨p, _, hp⟩ => (empty p hp).elim⟩
  obtain_dep ⟨m₁, G₁, b₁, a₁⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω emptyProgram hindexω hnω
  obtain_dep ⟨m₂, G₂, b₂, a₂⟩ :=
    sfm_eq_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₁.program hwitnessω hjω
  obtain_dep ⟨m₃, G₃, r₁₂, b₃, a₁₂⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₂.program (b₂.span emptyRoot b₁.root) b₂.root
  obtain_dep ⟨m₄, G₄, b₄, a₃⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₃.program hnω hwitnessω
  obtain_dep ⟨m₅, G₅, r₁₂₃, b₅, a₁₂₃⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₄.program (b₄.span r₁₂ b₃.root) b₄.root
  obtain_dep ⟨m₆, G₆, b₆, a₄⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₅.program hwitnessω hnextω
  obtain_dep ⟨m₇, G₇, root, b₇, a₅⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₆.program (b₆.span r₁₂₃ b₅.root) b₆.root
  refine ⟨m₇, G₇, root, b₇.program, b₇.root, ?_⟩
  intro E hE f hf x y hix hiy hlower hupper hjp
  have hfX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X := (hE f).mp hf
  have hxX : M.mem x X := hfX.output_mem_of_pairMember hix
  have hyX : M.mem y X := hfX.output_mem_of_pairMember hiy
  have hLowerX : M.mem lower X := hfX.output_mem_of_pairMember hlower
  have hUpperX : M.mem upper X := hfX.output_mem_of_pairMember hupper
  have first : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₁ m₁ emptyRoot f ↔ M.mem x lower :=
    (a₁ X R E f x lower hE hf hix hlower).trans
      ((sourceModel.2 x lower).trans
        ⟨fun h => h.2.2, fun h => ⟨hxX, hLowerX, h⟩⟩)
  have firstG₂ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₂ m₂ emptyRoot f ↔ M.mem x lower :=
    (b₂.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₁.program b₁.root X R E f).symm.trans first
  have second : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₂ m₂ m₁ f ↔ y = p :=
    a₂ X R E f y p hE hf hiy hjp
  have and₁₂ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₃ m₃ r₁₂ f ↔ M.mem x lower ∧ y = p :=
    (a₁₂ X R E f hf).trans (and_congr firstG₂ second)
  have third : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₄ m₄ m₃ f ↔ M.mem lower y :=
    (a₃ X R E f lower y hE hf hlower hiy).trans
      ((sourceModel.2 lower y).trans
        ⟨fun h => h.2.2, fun h => ⟨hLowerX, hyX, h⟩⟩)
  have and₁₂G₄ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₄ m₄ r₁₂ f ↔ M.mem x lower ∧ y = p :=
    (b₄.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₃.program b₃.root X R E f).symm.trans and₁₂
  have and₁₂₃ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₅ m₅ r₁₂₃ f ↔
      (M.mem x lower ∧ y = p) ∧ M.mem lower y :=
    (a₁₂₃ X R E f hf).trans (and_congr and₁₂G₄ third)
  have fourth : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₆ m₆ m₅ f ↔ M.mem y upper :=
    (a₄ X R E f y upper hE hf hiy hupper).trans
      ((sourceModel.2 y upper).trans
        ⟨fun h => h.2.2, fun h => ⟨hyX, hUpperX, h⟩⟩)
  have and₁₂₃G₆ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₆ m₆ r₁₂₃ f ↔
      (M.mem x lower ∧ y = p) ∧ M.mem lower y :=
    (b₆.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₅.program b₅.root X R E f).symm.trans and₁₂₃
  have final := (a₅ X R E f hf).trans (and_congr and₁₂₃G₆ fourth)
  simpa only [and_assoc] using final

/-- 固定参数投影分支的实际有限参数公式码。 -/
theoremₛ js_gap_projection_branch_formula_code_l
    {ω source X R C J n P d lower upper s bound index T K D term j p : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω) (params : Fn0_d n P d)
    (layout : Js_gap_formula_params_d n d lower upper s bound)
    (indexFresh : M.mem bound index) (indexω : M.mem index ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p) :
    ∃ formula, M.mem formula C ∧
      ∀ f, Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J →
        ∀ x g, M.mem x X → Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f index x g →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔
            Js_gap_skolem_relation_d V ω T K term d lower upper x) := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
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
  have jn : M.mem j n :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).input_mem_of_pairMember branch.1
  have jNext : M.mem j next := nextOrdinal.transitive n nNext j jn
  have jBound : M.mem j bound := boundOrdinal.transitive next nextBound j jNext
  have jω : M.mem j ω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive next nextω j jNext
  have jOrdinal : M.IsOrdinal j := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) j jω
  have nFresh : n ≠ index := by
    intro hEq
    have boundN : M.mem bound n := by simpa only [hEq] using indexFresh
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) n (nOrdinal.transitive bound boundN n nBound)
  have nextFresh : next ≠ index := by
    intro hEq
    have boundNext : M.mem bound next := by simpa only [hEq] using indexFresh
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) next
      (nextOrdinal.transitive bound boundNext next nextBound)
  have jFresh : j ≠ index := by
    intro hEq
    have boundJ : M.mem bound j := by simpa only [hEq] using indexFresh
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j (jOrdinal.transitive bound boundJ j jBound)
  have lowerRow : Rd_entry_d n lower s :=
    (hrows n lower).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have upperRow : Rd_entry_d next upper s :=
    (hrows next upper).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have parameterRow : Rd_entry_d j p s :=
    (hrows j p).mpr (Or.inl branch.1)
  obtain_dep ⟨witnessIndex, hWitness, witnessIndexω⟩ := hω.1.2 index indexω
  have indexWitness : M.mem index witnessIndex := hWitness.predecessor_mem
  have boundWitness : M.mem bound witnessIndex :=
    (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex witnessIndexω).transitive index indexWitness
      bound indexFresh
  have witnessNotOfBound {i : M.Domain} (hi : M.mem i bound) : i ≠ witnessIndex := by
    have iWitness : M.mem i witnessIndex :=
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex witnessIndexω).transitive
        bound boundWitness i hi
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex (hEq ▸ iWitness)
  have witnessNotIndex : index ≠ witnessIndex := by
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex (hEq ▸ indexWitness)
  have witnessNotN : n ≠ witnessIndex := witnessNotOfBound nBound
  have witnessNotNext : next ≠ witnessIndex := witnessNotOfBound nextBound
  have witnessNotJ : j ≠ witnessIndex := witnessNotOfBound jBound
  obtain_dep ⟨bodyLength, bodyProgram, bodyRoot, hBodyProgram, hBodyRoot,
    bodyDenotes⟩ :=
    js_gap_projection_order_atomic_program_l V (lower := lower) (upper := upper)
      (n := n) (next := next) (index := index) (witnessIndex := witnessIndex)
      (j := j) (p := p) hω sourceModel hnω nextω indexω witnessIndexω jω
  obtain_dep ⟨length, program, root, build, hex⟩ :=
    sfm_ex_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hBodyProgram witnessIndexω hBodyRoot
  obtain_dep ⟨formula, hFormulaPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total program root
  have hFormula : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω formula length program root :=
    ⟨hFormulaPair, build.program, build.root⟩
  have hFormulaC : M.mem formula C :=
    (codes formula).mpr ⟨length, program, root, hFormula⟩
  refine ⟨formula, hFormulaC, ?_⟩
  intro f agree hf x g hx hg
  have hgX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X :=
    hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) indexω hx
  have hgE : M.mem g E := (hE g).mpr hgX
  have lowerRowF : Rd_entry_d n lower f := (agree n lower nBound).mp lowerRow
  have upperRowF : Rd_entry_d next upper f := (agree next upper nextBound).mp upperRow
  have parameterRowF : Rd_entry_d j p f := (agree j p jBound).mp parameterRow
  have lowerRowG : Rd_entry_d n lower g :=
    (hg.2 n lower).mpr (Or.inr ⟨nFresh, lowerRowF⟩)
  have upperRowG : Rd_entry_d next upper g :=
    (hg.2 next upper).mpr (Or.inr ⟨nextFresh, upperRowF⟩)
  have parameterRowG : Rd_entry_d j p g :=
    (hg.2 j p).mpr (Or.inr ⟨jFresh, parameterRowF⟩)
  have variableRowG : Rd_entry_d index x g :=
    (hg.2 index x).mpr (Or.inl ⟨rfl, rfl⟩)
  have internalIff :
      (∃ y h, M.mem y X ∧ Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g witnessIndex y h ∧
        Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E bodyProgram bodyLength bodyRoot h) ↔
      Js_gap_projection_order_relation_d lower upper p x := by
    constructor
    · rintro ⟨y, h, hyX, hUpdate, hSat⟩
      have hhX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X :=
        hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX witnessIndexω hyX
      have hxRowH : Rd_entry_d index x h :=
        (hUpdate.2 index x).mpr (Or.inr ⟨witnessNotIndex, variableRowG⟩)
      have hyRowH : Rd_entry_d witnessIndex y h :=
        (hUpdate.2 witnessIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
      have lowerRowH : Rd_entry_d n lower h :=
        (hUpdate.2 n lower).mpr (Or.inr ⟨witnessNotN, lowerRowG⟩)
      have upperRowH : Rd_entry_d next upper h :=
        (hUpdate.2 next upper).mpr (Or.inr ⟨witnessNotNext, upperRowG⟩)
      have parameterRowH : Rd_entry_d j p h :=
        (hUpdate.2 j p).mpr (Or.inr ⟨witnessNotJ, parameterRowG⟩)
      have hbody := (bodyDenotes E hE h ((hE h).mpr hhX) x y
        hxRowH hyRowH lowerRowH upperRowH parameterRowH).mp hSat
      obtain_dep ⟨hxLower, hyp, hLowerY, hyUpper⟩ := hbody
      subst y
      exact ⟨hxLower, hLowerY, hyUpper⟩
    · rintro ⟨hxLower, hLowerP, hpUpper⟩
      have hpX : M.mem p X :=
        js_gap_projection_branch_value_mem_l V graph branch hx
      obtain_dep ⟨h, hUpdate, _⟩ :=
        senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hgX witnessIndexω hpX
      have hhX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X :=
        hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX witnessIndexω hpX
      have hxRowH : Rd_entry_d index x h :=
        (hUpdate.2 index x).mpr (Or.inr ⟨witnessNotIndex, variableRowG⟩)
      have hpWitnessRowH : Rd_entry_d witnessIndex p h :=
        (hUpdate.2 witnessIndex p).mpr (Or.inl ⟨rfl, rfl⟩)
      have lowerRowH : Rd_entry_d n lower h :=
        (hUpdate.2 n lower).mpr (Or.inr ⟨witnessNotN, lowerRowG⟩)
      have upperRowH : Rd_entry_d next upper h :=
        (hUpdate.2 next upper).mpr (Or.inr ⟨witnessNotNext, upperRowG⟩)
      have parameterRowH : Rd_entry_d j p h :=
        (hUpdate.2 j p).mpr (Or.inr ⟨witnessNotJ, parameterRowG⟩)
      have hSat := (bodyDenotes E hE h ((hE h).mpr hhX) x p
        hxRowH hpWitnessRowH lowerRowH upperRowH parameterRowH).mpr
          ⟨hxLower, rfl, hLowerP, hpUpper⟩
      exact ⟨p, h, hpX, hUpdate, hSat⟩
  have hdecode : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E program length root g :=
    satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hFormula hE
  have hrelation := js_gap_projection_branch_relation_iff_l V
    (lower := lower) (upper := upper) graph branch hx
  exact hdecode.trans ((hex X R E g hgE).trans (internalIff.trans hrelation))

/-- 真实投影分支直接满足上述有限参数公式码证书。 -/
theoremₛ js_gap_projection_branch_formula_certificate_l
    {ω source X R C J T K D term P d lower upper j p : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (hullSubset : M.MemberSubset J X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p) :
    Js_gap_skolem_formula_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper := by
  intro n hn params s bound index layout indexFresh indexω
  exact js_gap_projection_branch_formula_code_l V hω sourceModel codes hullSubset
    hn params layout indexFresh indexω graph branch

/-- 固定参数投影分支的完整旧壳 TV 消费者。 -/
theoremₛ js_gap_projection_branch_witness_of_tv_l
    {ω Ω source X R u C S T₀ D₀ K₀ T D K ν A c d term lower upper J j p : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (branch : Js_gap_projection_term_branch_d V ω T K term d X j p)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem y J ∧ M.mem e lower ∧ M.mem lower y ∧
      M.mem y upper ∧ y = p ∧ Js_gap_term_value_d V ω T K term e d y ∧
      Js_gap_skolem_relation_d V ω T K term d lower upper e := by
  have certificate := js_gap_projection_branch_formula_certificate_l V (P := A)
    (lower := lower) (upper := upper)
    hω sourceModel skolem.codes hullSubset graph branch
  obtain_dep ⟨e, y, heJ, heLower, hLowerY, hyUpper, hyValue⟩ :=
    js_gap_skolem_witness_of_tv_l V hω hΩ ΩX νΩ tv certificate hullSubset
      hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
  have heX : M.mem e X := hullSubset e heJ
  have hyp : y = p := js_gap_projection_branch_value_eq_l V graph branch heX hyValue
  subst y
  have hpJ : M.mem p J := paramsJ j p branch.1
  have heRelation : Js_gap_skolem_relation_d V ω T K term d lower upper e :=
    ⟨heLower, p, hyValue, hLowerY, hyUpper⟩
  exact ⟨e, p, heJ, hpJ, heLower, hLowerY, hyUpper, rfl, hyValue, heRelation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
