import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapTermParameterProgram
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource

/-! # 4.31 Mitchell 司寇伦项的复合句法分支

本模块把两个层次分开。第一个层次是已经构造的宿主有限参数原子编译：
任意原 AST 都可在指定的内部坐标上编译成实际公式码，并保留对全部赋值的
语义证书。第二个层次是一般内部有限参数的复合程序：给定原司寇伦项公式的
满足读法 `Js_gap_term_output_code_d`，程序在旧壳的同一赋值上连接
`x ∈ lower`、原项公式、`lower ∈ y` 和 `y ∈ upper`，再用存在指令释放见证。

`Js_gap_term_output_code_d` 是原 Σ₁ 司寇伦标签到内部有限参数公式的桥接接口。
本文件不把该接口伪装成已经证明的一般编译定理，也不要求原运算图或分离
关系集属于旧壳。桥接应通过原标签的公式码、`ssk_wit_decode_l` 和原项行
读法完成；本模块只消费这一明确接口。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原项行与原司寇伦选择规则的非平凡复合关系。 -/
def Js_gap_composite_skolem_relation_d
    (ω source X u T K term d lower upper x : M.Domain) : Prop :=
  M.mem x lower ∧ ∃ y p,
    Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d y p ∧
    Ssk_choice_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u p y ∧
    M.mem lower y ∧ M.mem y upper

/-- 原 Σ₁ 项公式在旧壳同一赋值上的满足读法。

见证坐标严格高于写入变元的坐标。公式码只依赖于实际有限参数布局，不依赖
于某个候选输入；同一个码在所有输入上使用。反向读法必须由原项行语义证明，
不能仅由原司寇伦图的单向选择规则替代。 -/
def Js_gap_term_output_code_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term P d lower upper : M.Domain) : Prop :=
  ∀ n, M.mem n ω → Fn0_d n P d →
    ∀ s bound index, Js_gap_formula_params_d n d lower upper s bound →
      M.mem bound index → M.mem index ω →
      ∃ witnessIndex code,
        M.mem index witnessIndex ∧ M.mem witnessIndex ω ∧ M.mem code C ∧
        ∀ f, Senv_agree_d I bound s f → M.IsSetFunctionFromTo I f ω J →
          ∀ x g, M.mem x X → Senv_update_d I f index x g →
            ∀ y h, M.mem y X → Senv_update_d I g witnessIndex y h →
              (Satisfies_d I ω source code h ↔
                ∃ p, Js_gap_term_row_d I ω T K term x d y p)

/-- 原运算图码保持不变时，行可按函数图逐点映射。 -/
theoremₛ js_gap_term_row_map_graph_l
    {ω T K K' term e d y p : M.Domain}
    (rows : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b K → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b K')
    (row : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term e d y p) :
    Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K' term e d y p := by
  obtain_dep ⟨n, P, s, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩ := row
  exact ⟨n, P, s, zero, hn, hs, hzero, hread, hterm, hpair, rows p y hrow⟩

/-- 原项值可按实际函数图行映射，不要求整张运算图属于旧壳。 -/
theoremₛ js_gap_term_value_map_graph_l
    {ω T K K' term e d y : M.Domain}
    (rows : ∀ p z, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p z K → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p z K')
    (value : Js_gap_term_value_d V ω T K term e d y) :
    Js_gap_term_value_d V ω T K' term e d y := by
  obtain_dep ⟨p, row⟩ := (js_gap_term_value_iff_row_l V).mp value
  exact (js_gap_term_value_iff_row_l V).mpr
    ⟨p, js_gap_term_row_map_graph_l V rows row⟩

/-- 同一司寇伦图上的复合关系与完整 Mitchell 关系等价。 -/
theoremₛ js_gap_composite_skolem_relation_iff_l
    {ω source X u C S T₀ D₀ K T term d lower upper x : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K) :
    Js_gap_composite_skolem_relation_d V ω source X u T K term d lower upper x ↔
      Js_gap_skolem_relation_d V ω T K term d lower upper x := by
  constructor
  · rintro ⟨hx, y, p, row, _, hlower, hupper⟩
    exact ⟨hx, y, (js_gap_term_value_iff_row_l V).mpr ⟨p, row⟩, hlower, hupper⟩
  · rintro ⟨hx, y, hvalue, hlower, hupper⟩
    obtain_dep ⟨p, row⟩ := (js_gap_term_value_iff_row_l V).mp hvalue
    exact ⟨hx, y, p, row,
      skolem.select p y (js_gap_term_row_output_l V row), hlower, hupper⟩

/-- 宿主 Nat 有限的原子编译：原 AST 在指定内部坐标上变成实际公式码。

该定理使用原编译器的全赋值语义，不预设任何候选值。它只覆盖宿主有限的
`Fin d` 参数列；`Fn0_d n P d` 中的内部有限 `n` 仍需单独的桥接证明。 -/
theoremₛ js_gap_source_compile_coordinates_l
    {ω : M.Domain} (hω : M.IsOmega ω)
    {a d : Nat} (φ : Formula a d) (hφ : φ.FreeClosed)
    (v : Fin d → M.Domain) (σ : M.Domain)
    (hσ : M.mem σ ω) (hv : ∀ i, M.mem (v i) σ)
    (e : M.Domain) (he : Num_d 0 e) :
    ∃ code n F k, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code n F k ∧
      Scompile_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F k v φ := by
  have hF : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e e :=
    ⟨num_mem_l (ZFC.models_zf_l V).1 hω he, Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) he,
      fun _ _ h => h.elim fun p hp => (he p hp.2).elim⟩
  obtain_dep ⟨n, F, k, build, compile⟩ :=
    source_compile_core_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (source_core_l φ) (source_core_closed_l φ hφ)
      v hσ hv hF
  obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total F k
  have hcompile : Scompile_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F k v φ := by
    intro X R hX E hE f hf ρ hρ
    exact (compile X R hX E hE f hf ρ hρ).trans (source_core_sat_l φ ρ)
  exact ⟨code, n, F, k, ⟨hcode, build.program, build.root⟩, hcompile⟩

/-- 指定坐标编译的实际消费者：同时给出公式码、赋值和原 AST 的满足等价。 -/
theoremₛ js_gap_source_satisfaction_on_coordinates_l
    {ω c X R : M.Domain} (hω : M.IsOmega ω)
    (hM : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    {d : Nat} (φ : Formula 1 d) (hφ : φ.FreeClosed)
    (v : Fin d → M.Domain) (σ : M.Domain)
    (hσ : M.mem σ ω) (hv : ∀ i, M.mem (v i) σ)
    (hvInj : Function.Injective v)
    (e : M.Domain) (he : Num_d 0 e)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) hM.2.1) d) :
    ∃ code E f, (∃ n F k, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code n F k) ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X ∧ M.mem f E ∧
      (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c code f ↔ Formula.satisfies ρ φ) := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨code, n, F, k, hCode, hcompile⟩ :=
    js_gap_source_compile_coordinates_l V hω φ hφ v σ hσ hv e he
  have hvω : ∀ i, M.mem (v i) ω := fun i =>
    (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive σ hσ (v i) (hv i)
  obtain_dep ⟨f, hf, hrows⟩ :=
    senv_params_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hE hM.2.1 v (fun i => (ρ.bound i).val) hvInj hvω
      (fun i => (ρ.bound i).property)
  refine ⟨code, E, f, ⟨n, F, k, hCode⟩, hE, hf, ?_⟩
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 hM hCode hE).trans
    (hcompile X R hM.2.1 E hE f hf ρ hrows)

/-- 把原项公式的满足读法接到旧壳同一赋值，并释放变化的司寇伦见证。 -/
theoremₛ js_gap_composite_skolem_formula_code_l
    {ω source X R u C S T₀ D₀ K T term P d lower upper J n s bound index : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω) (params : Fn0_d n P d)
    (layout : Js_gap_formula_params_d n d lower upper s bound)
    (indexFresh : M.mem bound index) (indexω : M.mem index ω)
    (termCode : Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper) :
    ∃ formula, M.mem formula C ∧
      ∀ f, Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J →
        ∀ x g, M.mem x X → Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f index x g →
          (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔
            Js_gap_composite_skolem_relation_d V ω source X u T K term d lower upper x) := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨next, hNext, hBound, hrows⟩ := (show Js_gap_formula_params_d n d lower upper s bound from layout)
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
  obtain_dep ⟨witnessIndex, code, indexWitness, witnessω, codeC, denotes⟩ :=
    termCode n hnω params s bound index layout indexFresh indexω
  have witnessOrdinal : M.IsOrdinal witnessIndex :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex witnessω
  have boundWitness : M.mem bound witnessIndex :=
    witnessOrdinal.transitive index indexWitness bound indexFresh
  have witnessNotOfBound {i : M.Domain} (hi : M.mem i bound) : i ≠ witnessIndex := by
    have iWitness : M.mem i witnessIndex :=
      witnessOrdinal.transitive bound boundWitness i hi
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex (hEq ▸ iWitness)
  have witnessNotIndex : index ≠ witnessIndex := by
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) witnessIndex (hEq ▸ indexWitness)
  have witnessNotN : n ≠ witnessIndex := witnessNotOfBound nBound
  have witnessNotNext : next ≠ witnessIndex := witnessNotOfBound nextBound
  obtain_dep ⟨length, program, root, hCode⟩ := (skolem.codes code).mp codeC
  obtain_dep ⟨m₁, G₁, b₁, a₁⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hCode.2.1 indexω hnω
  obtain_dep ⟨m₂, G₂, r₂, b₂, a₂⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₁.program b₁.root (b₁.span root hCode.2.2)
  obtain_dep ⟨m₃, G₃, b₃, a₃⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₂.program hnω witnessω
  obtain_dep ⟨m₄, G₄, r₄, b₄, a₄⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₃.program (b₃.span r₂ b₂.root) b₃.root
  obtain_dep ⟨m₅, G₅, b₅, a₅⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₄.program witnessω nextω
  obtain_dep ⟨m₆, G₆, bodyRoot, b₆, a₆⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₅.program (b₅.span r₄ b₄.root) b₅.root
  obtain_dep ⟨m₇, G₇, finalRoot, b₇, a₇⟩ :=
    sfm_ex_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₆.program witnessω b₆.root
  obtain_dep ⟨formula, hFormulaPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total G₇ finalRoot
  have hFormula : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω formula m₇ G₇ finalRoot :=
    ⟨hFormulaPair, b₇.program, b₇.root⟩
  have formulaC : M.mem formula C :=
    (skolem.codes formula).mpr ⟨m₇, G₇, finalRoot, hFormula⟩
  refine ⟨formula, formulaC, ?_⟩
  intro f agree hf x g hx hg
  have hgX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X :=
    hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) indexω hx
  have hgE : M.mem g E := (hE g).mpr hgX
  have lowerRowF : Rd_entry_d n lower f := (agree n lower nBound).mp lowerRow
  have upperRowF : Rd_entry_d next upper f := (agree next upper nextBound).mp upperRow
  have lowerRowG : Rd_entry_d n lower g :=
    (hg.2 n lower).mpr (Or.inr ⟨nFresh, lowerRowF⟩)
  have upperRowG : Rd_entry_d next upper g :=
    (hg.2 next upper).mpr (Or.inr ⟨nextFresh, upperRowF⟩)
  have variableRowG : Rd_entry_d index x g :=
    (hg.2 index x).mpr (Or.inl ⟨rfl, rfl⟩)
  have bodyRead (y : M.Domain) (h : M.Domain) (hyX : M.mem y X)
      (hUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g witnessIndex y h)
      (hxRow : Rd_entry_d index x h) (hyRow : Rd_entry_d witnessIndex y h)
      (hLowerRow : Rd_entry_d n lower h) (hUpperRow : Rd_entry_d next upper h) :
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₆ m₆ bodyRoot h ↔
        M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h ∧
          M.mem lower y ∧ M.mem y upper := by
    have hhX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X :=
      hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX witnessω hyX
    have hhE : M.mem h E := (hE h).mpr hhX
    have hxX : M.mem x X := hhX.output_mem_of_pairMember hxRow
    have hyX' : M.mem y X := hhX.output_mem_of_pairMember hyRow
    have hLowerX : M.mem lower X := hhX.output_mem_of_pairMember hLowerRow
    have hUpperX : M.mem upper X := hhX.output_mem_of_pairMember hUpperRow
    have first : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₁ m₁ length h ↔ M.mem x lower :=
      (a₁ X R E h x lower hE hhE hxRow hLowerRow).trans
        ((sourceModel.2 x lower).trans
          ⟨fun h => h.2.2, fun h => ⟨hxX, hLowerX, h⟩⟩)
    have codeSat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E program length root h ↔
        Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h :=
      (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hCode hE).symm
    have codeG₁ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₁ m₁ root h ↔ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h :=
      (b₁.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hCode.2.1 hCode.2.2 X R E h).symm.trans codeSat
    have and₁₂ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₂ m₂ r₂ h ↔
        M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h :=
      (a₂ X R E h hhE).trans (and_congr first codeG₁)
    have third : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₃ m₃ m₂ h ↔ M.mem lower y :=
      (a₃ X R E h lower y hE hhE hLowerRow hyRow).trans
        ((sourceModel.2 lower y).trans
          ⟨fun h => h.2.2, fun h => ⟨hLowerX, hyX', h⟩⟩)
    have and₁₂G₃ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₃ m₃ r₂ h ↔
        M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h :=
      (b₃.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₂.program b₂.root X R E h).symm.trans and₁₂
    have and₁₂₃ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₄ m₄ r₄ h ↔
        (M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h) ∧ M.mem lower y :=
      (a₄ X R E h hhE).trans (and_congr and₁₂G₃ third)
    have fifth : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₅ m₅ m₄ h ↔ M.mem y upper :=
      (a₅ X R E h y upper hE hhE hyRow hUpperRow).trans
        ((sourceModel.2 y upper).trans
          ⟨fun h => h.2.2, fun h => ⟨hyX', hUpperX, h⟩⟩)
    have and₁₂₃G₅ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₅ m₅ r₄ h ↔
        (M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h) ∧ M.mem lower y :=
      (b₅.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₄.program b₄.root X R E h).symm.trans and₁₂₃
    have result := (a₆ X R E h hhE).trans (and_congr and₁₂₃G₅ fifth)
    simpa only [and_assoc] using result
  have hdecode : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g ↔
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E G₇ m₇ finalRoot g :=
    satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hFormula hE
  refine hdecode.trans ((a₇ X R E g hgE).trans ?_)
  constructor
  · rintro ⟨y, h, hyX, hUpdate, hSat⟩
    have hhX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X :=
      hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX witnessω hyX
    have hxRowH : Rd_entry_d index x h :=
      (hUpdate.2 index x).mpr (Or.inr ⟨witnessNotIndex, variableRowG⟩)
    have hyRowH : Rd_entry_d witnessIndex y h :=
      (hUpdate.2 witnessIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
    have lowerRowH : Rd_entry_d n lower h :=
      (hUpdate.2 n lower).mpr (Or.inr ⟨witnessNotN, lowerRowG⟩)
    have upperRowH : Rd_entry_d next upper h :=
      (hUpdate.2 next upper).mpr (Or.inr ⟨witnessNotNext, upperRowG⟩)
    have hbody := (bodyRead y h hyX hUpdate hxRowH hyRowH lowerRowH upperRowH).mp hSat
    obtain_dep ⟨hxLower, hSatCode, hLowerY, hyUpper⟩ := hbody
    obtain_dep ⟨p, row⟩ :=
      (denotes f agree hf x g hx hg y h hyX hUpdate).mp hSatCode
    exact ⟨hxLower, y, p, row,
      skolem.select p y (js_gap_term_row_output_l V row), hLowerY, hyUpper⟩
  · rintro ⟨hxLower, y, p, row, _, hLowerY, hyUpper⟩
    have hyX : M.mem y X :=
      skolem.graph.output_mem_of_pairMember (js_gap_term_row_output_l V row)
    obtain_dep ⟨h, hUpdate, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hgX witnessω hyX
    have hxRowH : Rd_entry_d index x h :=
      (hUpdate.2 index x).mpr (Or.inr ⟨witnessNotIndex, variableRowG⟩)
    have hyRowH : Rd_entry_d witnessIndex y h :=
      (hUpdate.2 witnessIndex y).mpr (Or.inl ⟨rfl, rfl⟩)
    have lowerRowH : Rd_entry_d n lower h :=
      (hUpdate.2 n lower).mpr (Or.inr ⟨witnessNotN, lowerRowG⟩)
    have upperRowH : Rd_entry_d next upper h :=
      (hUpdate.2 next upper).mpr (Or.inr ⟨witnessNotNext, upperRowG⟩)
    have hSatCode :=
      (denotes f agree hf x g hx hg y h hyX hUpdate).mpr ⟨p, row⟩
    have hSatBody :=
      (bodyRead y h hyX hUpdate hxRowH hyRowH lowerRowH upperRowH).mpr
        ⟨hxLower, hSatCode, hLowerY, hyUpper⟩
    exact ⟨y, h, hyX, hUpdate, hSatBody⟩

/-- 复合句法证书直接满足原有限参数公式码接口。 -/
theoremₛ js_gap_composite_skolem_formula_certificate_l
    {ω source X R u C S T₀ D₀ K T term P d lower upper J : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (hullSubset : M.MemberSubset J X)
    (termCode : Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper) :
    Js_gap_skolem_formula_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term P d lower upper := by
  intro n hn params s bound index layout indexFresh indexω
  obtain_dep ⟨formula, hFormula, denotes⟩ :=
    js_gap_composite_skolem_formula_code_l V hω sourceModel skolem hullSubset
      hn params layout indexFresh indexω termCode
  refine ⟨formula, hFormula, ?_⟩
  intro f agree hf x g hx hg
  exact (denotes f agree hf x g hx hg).trans
    (js_gap_composite_skolem_relation_iff_l V skolem)

/-- 变化司寇伦规则的旧壳 Tarski–Vaught 消费者。

初始项值取在原司寇伦图 `K₀` 中；输出项值通过 `rows` 逐行映射到目标图 `K`。
原运算图、参数图与分离关系集都不作为旧壳元素使用。 -/
theoremₛ js_gap_composite_skolem_witness_of_tv_l
    {ω Ω source X R u C S T₀ D₀ K₀ T D K ν A c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (rows : ∀ p y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y K)
    (hullSubset : M.MemberSubset J X)
    (termCode : Js_gap_term_output_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K₀ term A d lower upper)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  have certificate := js_gap_composite_skolem_formula_certificate_l V (P := A)
    hω sourceModel skolem hullSubset termCode
  obtain_dep ⟨e, y, heJ, heLower, hLowerY, hyUpper, hyValue⟩ :=
    js_gap_skolem_witness_of_tv_l V hω hΩ ΩX νΩ tv certificate hullSubset
      hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
  exact ⟨e, y, heJ, heLower, hLowerY, hyUpper,
    js_gap_term_value_map_graph_l V rows hyValue⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
