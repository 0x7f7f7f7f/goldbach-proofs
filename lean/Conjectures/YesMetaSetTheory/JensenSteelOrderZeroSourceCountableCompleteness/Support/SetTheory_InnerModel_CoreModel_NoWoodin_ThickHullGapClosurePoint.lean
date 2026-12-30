import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursion

/-! # 4.31 闭合点的最小见证消费者

本模块只消费第 46 轮历史图中的实际种子、壳和最小遗漏点。旧壳在
`bξ` 以下的见证先被送入 `Def^W`，再由下一强厚壳包含；有限参数图的
每个值也由原壳的种子字段送入该壳。利用零行以上无可定义序数的界，
导出 Mitchell 见证不在厚壳交中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 旧壳中严格低于原 `bξ` 行的见证必在 `Def^W`。 -/
theoremₛ js_gap_old_hull_below_mem_def_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      ξ J b e : M.Domain}
    (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d ξ J H) (hb : Rd_entry_d ξ b B)
    (eJ : M.mem e J) (eb : M.mem e b) :
    M.mem e Q := by
  apply Classical.byContradiction
  intro eOutside
  have first := history.firstGaps ξ J b hJ hb
  have eΩ : M.mem e Ω := hΩ.transitive b first.1 e eb
  rcases first.2.2.2 e eΩ eJ eOutside with same | bInE
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b (same ▸ eb)
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) e ((hΩ.mem eΩ).transitive b bInE e eb)

/-- `Def^W` 的成员属于历史图中的任一强厚壳。 -/
theoremₛ js_gap_def_mem_history_hull_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B U
      next A J e : M.Domain}
    (δX : M.MemberSubset δ X)
    (thickSpec : ∀ C, M.mem C U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed C)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hA : Rd_entry_d next A G) (hJ : Rd_entry_d next J H)
    (eQ : M.mem e Q) :
    M.mem e J := by
  have strongA := history.strong next A hA
  have thickA : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A :=
    ⟨fun x hx => δX x (strongA.1.1 x hx), A, strongA, fun _ hx => hx⟩
  have hAU : M.mem A U := (thickSpec A).mpr thickA
  have hullA := history.oldHulls next A J hA hJ
  exact ((defSpec e).mp eQ).2 A hAU J hullA

/-- 有限参数图的每个值由种子的包含关系进入原壳。 -/
theoremₛ js_finite_params_values_mem_hull_l
    {ω X T K A J P n d i x : M.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (params : Fn0_d n P d)
    (subset : M.MemberSubset P A)
    (row : Rd_entry_d i x d) :
    M.mem x J := by
  have xP := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).output_mem_of_pairMember row
  exact hull.1 x (subset x xP)

/-- 原运算图的实际一行，参数列依次为首参数 `e` 和有限参数图 `d` 的值。 -/
def Js_gap_term_value_d (ω T K term e d y : M.Domain) : Prop :=
  ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n P ∧
    (∀ x, ¬ M.mem x zero) ∧
    (∀ i x, Rd_entry_d i x s ↔ i = zero ∧ x = e ∨
      ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j x d) ∧
    M.mem term T ∧ KPair_d M p term s ∧ Rd_entry_d p y K

private theoremₛ js_gap_term_value_mem_hull_l
    {ω X T K A J term e d y : M.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (eJ : M.mem e J) (params : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (value : Js_gap_term_value_d V ω T K term e d y) : M.mem y J := by
  obtain_dep ⟨n, P, s, p, zero, hn, hf, _, read, tag, code, row⟩ := value
  have intoHull : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n J := by
    refine ⟨hf.1, hf.2.1, fun i hi => ?_⟩
    obtain_dep ⟨x, _, ix⟩ := hf.2.2 i hi
    have xJ : M.mem x J := by
      rcases (read i x).mp ix with ⟨_, rfl⟩ | ⟨j, _, jx⟩
      · exact eJ
      · exact params j x jx
    exact ⟨x, xJ, ix⟩
  exact hull.2.2.1 y ⟨n, s, term, p, hn, intoHull, tag, code, row⟩

/-- 在极限闭合点处，`ν` 不在由 `ν ∪ Γν+1` 生成的原壳中。

`finiteNormalForm` 是从壳成员关系提取 `c`、有限参数图和原司寇伦项的
标准形接口；`skolemWitness` 是旧壳中的存在见证接口。`decreasing` 补出当前历史结构
尚未记录的种子递减不变量。另使用零行的最小遗漏点严格高于整个可定义序数迹。 -/
theoremₛ js_thick_gap_closure_point_not_mem_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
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
    (skolemWitness :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G →
        Rd_entry_d ν₁ J H →
        Rd_entry_d ν₁ b B →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν →
        Rd_entry_d ξ Aξ G →
        Rd_entry_d ξ Jξ H →
        Rd_entry_d ξ bξ B →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aξ Jξ →
        M.MemberSubset A Aξ →
        M.MemberSubset J Jξ →
        M.mem bξ ν →
        M.mem c bξ →
        M.mem ν b →
        M.mem bξ Jξ →
        M.mem b Jξ →
        (∀ i x, Rd_entry_d i x d → M.mem x Jξ) →
        ∃ e y,
          M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
            Js_gap_term_value_d V ω T K term e d y) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  have ν₁ν₂ : M.mem ν₁ ν₂ := hν₂.predecessor_mem
  obtain_dep ⟨A, _, hA⟩ := history.seeds.2.1 ν₁ ν₁ν₂
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁ν₂
  obtain_dep ⟨b, _, hb⟩ := history.gaps.2.1 ν₁ ν₁ν₂
  have strongA := history.strong ν₁ A hA
  have AX : M.MemberSubset A X := fun x hx => δX x (strongA.1.1 x hx)
  have νX : M.MemberSubset ν X := fun x hx => ΩX x (hΩ.transitive ν νΩ x hx)
  obtainₛ seed, seedRead := ⟪x ∈ X | x ∈ ν ∨ x ∈ A⟫
  have seedUnion x : M.mem x seed ↔ M.mem x ν ∨ M.mem x A :=
    (seedRead x).trans ⟨And.right, fun h => ⟨h.elim (νX x) (AX x), h⟩⟩
  have seedX : M.MemberSubset seed X := fun x hx => ((seedRead x).mp hx).1
  obtain_dep ⟨_, _, hull, _, _, _, _, _, hullRelation⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph seedX
  refine ⟨A, seed, hull, hA, strongA, seedUnion, hullRelation, ?_⟩
  intro νhull
  obtain_dep ⟨c, d, term, cν, finite, termAt⟩ :=
    finiteNormalForm A seed hull hA seedUnion hullRelation νhull
  obtain_dep ⟨ξ, bξ, hξν, hbξ, cBelow⟩ := unbounded c cν
  have bξν : M.mem bξ ν := closed ξ bξ hξν hbξ
  have νν₁ : M.mem ν ν₁ := hν₁.predecessor_mem
  have hξν₁ : M.mem ξ ν₁ := hν₁Ordinal.transitive ν νν₁ ξ hξν
  have hξν₂ : M.mem ξ ν₂ := history.lengthOrdinal.transitive ν₁ ν₁ν₂ ξ hξν₁
  obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ hξν₂
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ hξν₂
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have seedDecrease : M.MemberSubset A Aξ := decreasing ξ ν₁ Aξ A hξν₁ hAξ hA
  have hullDecrease : M.MemberSubset J Jξ :=
    nextHull.2.2.2 Jξ
      (fun x hx => oldHull.1 x (seedDecrease x hx)) oldHull.2.2.1
  have nextFirst := history.firstGaps ν₁ J b hJ hb
  have oldFirst := history.firstGaps ξ Jξ bξ hJξ hbξ
  have bJξ : M.mem b Jξ := hullDecrease b nextFirst.2.1
  have bξJξ : M.mem bξ Jξ := oldFirst.2.1
  have νν₂ := history.lengthOrdinal.transitive ν₁ ν₁ν₂ ν νν₁
  obtain_dep ⟨Jν, _, hJν⟩ := history.hulls.2.1 ν νν₂
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νν₂
  have bνΩ := (history.firstGaps ν Jν bν hJν hbν).1
  have bνb := history.increasing ν ν₁ bν b νν₁ hbν hb
  have νb : M.mem ν b := by
    rcases hΩ.compare_eq_l (ZFC.models_zf_l V).1 νΩ bνΩ with same | less | greater
    · exact same.symm ▸ bνb
    · exact (hΩ.mem nextFirst.1).transitive bν bνb ν less
    · obtain_dep ⟨i, bi, hi, row, bνbi⟩ := unbounded bν greater
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) bν
        ((hΩ.mem bνΩ).transitive bi (history.increasing i ν bi bν hi row hbν) bν bνbi)).elim
  obtain_dep ⟨n, hn, hd⟩ := finite
  have paramsOld : ∀ i x, Rd_entry_d i x d → M.mem x Jξ := by
    intro i x row
    exact js_finite_params_values_mem_hull_l V oldHull hd seedDecrease row
  obtain_dep ⟨e, y, eJξ, ebξ, bξy, yb, termAtE⟩ :=
    skolemWitness A J b c d term ξ Aξ Jξ bξ hA hJ hb cν ⟨n, hn, hd⟩ termAt
      hξν hAξ hJξ hbξ nextHull oldHull seedDecrease hullDecrease bξν cBelow νb
      bξJξ bJξ paramsOld
  have eQ : M.mem e Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJξ hbξ eJξ ebξ
  have eJ : M.mem e J :=
    js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ eQ
  have paramsNext : ∀ i x, Rd_entry_d i x d → M.mem x J := by
    intro i x row
    exact js_finite_params_values_mem_hull_l V nextHull hd (fun _ hx => hx) row
  have yJ := js_gap_term_value_mem_hull_l V nextHull eJ paramsNext termAtE
  have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hb yJ yb
  have yΩ := hΩ.transitive b nextFirst.1 y yb
  have yb₀ := defBelowZeroGap y yΩ yQ
  have ybξ : M.mem y bξ := by
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hξν) with eq | less | greater
    · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ bξ (eq ▸ zeroRow) hbξ
      exact same ▸ yb₀
    · exact (hΩ.mem oldFirst.1).transitive b₀
        (history.increasing zero ξ b₀ bξ less zeroRow hbξ) y yb₀
    · exact (zeroEmpty ξ greater).elim
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) bξ ((hΩ.mem oldFirst.1).transitive y ybξ bξ bξy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
