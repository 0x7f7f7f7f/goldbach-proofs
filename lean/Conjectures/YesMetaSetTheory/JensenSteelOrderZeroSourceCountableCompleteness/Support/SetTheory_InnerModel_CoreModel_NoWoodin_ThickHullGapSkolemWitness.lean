import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePoint
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullCollapse

/-! # 4.31 Mitchell 闭合点中的旧壳司寇伦见证

旧壳不需要另外假设满足目标公式。固定源模型的一张司寇伦选择子图后，
原有限元壳对该子图封闭；已有有限支撑定理由此给出完整内部 Tarski–Vaught。
目标公式只把原司寇伦项的有限元读法作为可核对的可表达性证书输入。

公式体的语义是
`x ∈ bξ ∧ ∃ y, τ[x,d] = y ∧ bξ ∈ y ∧ y ∈ bν+1`。
统一赋值由有限参数图的逐点旧壳成员关系实际构造，不要求原运算图 `K`
或参数图 `d` 本身是旧壳元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 公式赋值所用的有限参数图：先保留 `d` 的全部行，再依次追加下界和上界。 -/
def Js_gap_formula_params_d (n d lower upper s bound : M.Domain) : Prop :=
  ∃ next, M.SuccessorOf next n ∧ M.SuccessorOf bound next ∧
    ∀ i x, Rd_entry_d i x s ↔
      Rd_entry_d i x d ∨ (i = n ∧ x = lower) ∨ (i = next ∧ x = upper)

/-- Mitchell 见证公式体在原有限元图上的精确语义。 -/
def Js_gap_skolem_relation_d
    (ω T K term d lower upper x : M.Domain) : Prop :=
  M.mem x lower ∧ ∃ y, Js_gap_term_value_d V ω T K term x d y ∧
    M.mem lower y ∧ M.mem y upper

/-- 原司寇伦项可表达性证书。

公式码可依赖实际有限参数图及新鲜见证索引。`denotes` 对由
`Js_gap_formula_params_d` 编码的统一赋值核对公式真值；调用方只需证明该
内部公式确实表达 `Js_gap_skolem_relation_d`，无需假设旧壳满足它。 -/
def Js_gap_skolem_formula_code_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term P d lower upper : M.Domain) : Prop :=
  ∀ n, M.mem n ω → Fn0_d n P d →
    ∀ s bound index, Js_gap_formula_params_d n d lower upper s bound →
      M.mem bound index → M.mem index ω →
      ∃ formula, M.mem formula C ∧
        ∀ f, Senv_agree_d I bound s f → M.IsSetFunctionFromTo I f ω J →
          ∀ x g, M.mem x X → Senv_update_d I f index x g →
            (Satisfies_d I ω source formula g ↔
              Js_gap_skolem_relation_d V ω T K term d lower upper x)

/-- 逐点属于旧壳的有限参数图可扩张为 `ω → J` 的统一赋值。追加下界、上界
    只使用实际函数图行；整个原运算图 `K` 不必属于 `J`。 -/
theoremₛ js_gap_formula_assignment_l
    {ω n P J d lower upper : M.Domain}
    (hω : M.IsOmega ω) (hn : M.mem n ω) (params : Fn0_d n P d)
    (values : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (hLower : M.mem lower J) (hUpper : M.mem upper J) :
    ∃ s bound index f, Js_gap_formula_params_d n d lower upper s bound ∧
      Fn0_d bound J s ∧ M.mem bound index ∧ M.mem index ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J ∧ Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s f := by
  have nOrdinal : M.IsOrdinal n := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hn
  obtain_dep ⟨next, hNext, nextω⟩ := hω.1.2 n hn
  have nextOrdinal : M.IsOrdinal next := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) next nextω
  obtain_dep ⟨bound, hBound, boundω⟩ := hω.1.2 next nextω
  have boundOrdinal : M.IsOrdinal bound := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound boundω
  obtain_dep ⟨index, hIndex, indexω⟩ := hω.1.2 bound boundω
  have indexFresh : M.mem bound index := hIndex.predecessor_mem
  have paramsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d n P := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params
  have paramsJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d n J := by
    refine ⟨paramsFunction.1, paramsFunction.2.1, fun i hi => ?_⟩
    obtain_dep ⟨x, _, row⟩ := paramsFunction.2.2 i hi
    exact ⟨x, values i x row, row⟩
  have graph : Fn0_d n J d := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) paramsJ
  obtain_dep ⟨s₁, hs₁, read₁⟩ := js_thick_gap_graph_append_l (ZF.modelsKP (ZFC.models_zf_l V)) nOrdinal graph
    nextOrdinal hNext hLower
  obtain_dep ⟨s₂, hs₂, read₂⟩ := js_thick_gap_graph_append_l (ZF.modelsKP (ZFC.models_zf_l V)) nextOrdinal hs₁
    boundOrdinal hBound hUpper
  have s₂Function : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s₂ bound J := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hs₂
  obtain_dep ⟨f, filled, hf⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) s₂Function hLower
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) bound s₂ f := by
    intro i x hi
    refine ⟨fun row => (filled.2 i x).mpr
      ⟨(hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive bound boundω i hi, Or.inl ⟨hi, row⟩⟩, ?_⟩
    intro row
    rcases ((filled.2 i x).mp row).2 with ⟨_, entry⟩ | ⟨outside, _⟩
    · exact entry
    · exact (outside hi).elim
  refine ⟨s₂, bound, index, f, ⟨next, hNext, hBound, ?_⟩, hs₂, indexFresh, indexω, hf, agree⟩
  intro i x
  constructor
  · intro row
    rcases (read₂ i x).mp row with oldRow | upperRow
    · rcases (read₁ i x).mp oldRow with paramRow | lowerRow
      · exact Or.inl paramRow
      · exact Or.inr (Or.inl lowerRow)
    · exact Or.inr (Or.inr upperRow)
  · rintro (paramRow | lowerRow | upperRow)
    · exact (read₂ i x).mpr (Or.inl ((read₁ i x).mpr (Or.inl paramRow)))
    · exact (read₂ i x).mpr (Or.inl ((read₁ i x).mpr (Or.inr lowerRow)))
    · exact (read₂ i x).mpr (Or.inr upperRow)

/-- 原有限元壳对源司寇伦选择子图封闭时，该壳满足完整内部 Tarski–Vaught。 -/
theoremₛ js_fc_hull_tv_of_skolem_l
    {ω X T K A J source R p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J) : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J := by
  have sub : M.MemberSubset J X := hull.2.1
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ J := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨target, S, hS, elementary⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sourceModel.1
    skolem.codes sub (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sourceModel.1 reduct)
    (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub reduct)
  exact stv_of_selem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hS skolem.codes elementary

/-- 由完整 TV、公式可表达性证书和逐点有限参数构造旧壳中的 Mitchell 见证。 -/
theoremₛ js_gap_skolem_witness_of_tv_l
    {ω Ω source X C T K ν A c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (certificate : Js_gap_skolem_formula_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term A d lower upper)
    (hullSubset : M.MemberSubset J X)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  obtain_dep ⟨n, hn, params⟩ := finite
  obtain_dep ⟨s, bound, index, f, layout, _, indexFresh, indexω, hf, agree⟩ :=
    js_gap_formula_assignment_l V hω hn params paramsJ hLowerJ hUpperJ
  obtain_dep ⟨formula, hFormula, denotes⟩ :=
    certificate n hn params s bound index layout indexFresh indexω
  have hcΩ : M.mem c Ω := hΩ.transitive ν νΩ c hcν
  have hcX : M.mem c X := ΩX c hcΩ
  have hfX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω X := hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset
  obtain_dep ⟨g, hg, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hfX indexω hcX
  have hcSat : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source formula g :=
    (denotes f agree hf c g hcX hg).mpr
      ⟨hcLower, ν, termAt, hLowerν, hνUpper⟩
  obtain_dep ⟨e, h, heJ, heUpdate, heSat⟩ :=
    tv formula index f hFormula indexω hf ⟨c, g, hcX, hg, hcSat⟩
  have heX : M.mem e X := hullSubset e heJ
  obtain_dep ⟨heLower, y, yTerm, hLowerY, hyUpper⟩ :=
    (denotes f agree hf e h heX heUpdate).mp heSat
  exact ⟨e, y, heJ, heLower, hLowerY, hyUpper, yTerm⟩

/-- 源司寇伦选择子图给出旧壳见证，用于原闭合点遗漏证明。 -/
theoremₛ js_thick_gap_closure_point_skolem_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ source R p C S T₀ D₀ K₀ : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ Rd_entry_d ξ b B ∧ M.mem x b)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (formulaCode :
      ∀ A b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G → Rd_entry_d ν₁ b B → M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν → Rd_entry_d ξ Aξ G → Rd_entry_d ξ Jξ H → Rd_entry_d ξ bξ B →
        Js_gap_skolem_formula_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C Jξ T K term A d bξ b) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  refine js_thick_gap_closure_point_not_mem_l V history hω hΩ hν hν₁Ordinal hν₁ hν₂
    δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap closed unbounded
    decreasing finiteNormalForm ?_
  intro A J b c d term ξ Aξ Jξ bξ hA hJ hb hcν finite termAt hξν hAξ hJξ hbξ
    nextHull oldHull seedDecrease hullDecrease hbξν hcBelow hνb hbξJξ hbJξ paramsOld
  have tv := js_fc_hull_tv_of_skolem_l V hω sourceModel skolem labels rows oldHull
  have code := formulaCode A b c d term ξ Aξ Jξ bξ hA hb hcν finite termAt hξν hAξ hJξ hbξ
  exact js_gap_skolem_witness_of_tv_l V hω hΩ ΩX νΩ tv code oldHull.2.1 hcν finite termAt
    hbξν hcBelow hνb hbξJξ hbJξ paramsOld

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
