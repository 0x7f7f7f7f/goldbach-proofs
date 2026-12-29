import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.CertifiedActivationActualContinuation

/-! # 认证激活的首个后续存储阶段

在真实续档案中收集所有已经保存激活顶行的后续被动阶段。候选集由实际阶段行
分离得到；其非空性来自一条原 successor 或稳定 limit 激活规则，而不是来自
预设的最小候选。最小阶段仍由 `stacking_least_actual_activation_readback_l`
取出，并分别记录主动主行 `s` 所在的阶段 `σ` 与后续被动行 `q` 所在的阶段
`ζ`。原极限阶段的被动谓词 `P` 不含顶行 `r`，故该被动阶段本身也不是候选。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 真实续档案中的一条候选激活阶段行。`σ ∈ δ` 排除了主动阶段本身；其余
    字段说明被动行 `p` 在阶段 `δ` 实际存储了顶行 `r`。 -/
set_predicate Stacking_activation_candidate_row_d / stacking_activation_candidate_row_m
    (G σ r δ) in M using Z.1 :=
  ⟪σ ∈ δ ∧ ∃ p, ∃ v : 3,
      rd_entry0_sat_l(δ, p, G) ∧ rt_tuple_sat_l(v, p) ∧
      r ∈ v[⌜(2 : Fin 3)⌝ₛ]⟫

/-- 原 successor 或稳定 limit 规则同时给出真实阶段界。 -/
theoremₛ Stacking_actual_activation_stage_rule_d.stage_bounds_l
    {θ G σ r ζ : M.Domain}
    (rule : Stacking_actual_activation_stage_rule_d θ G σ r ζ) :
    M.mem ζ θ ∧ M.mem σ ζ := by
  cases rule <;> constructor <;> assumption

/-- 原后继或稳定极限保存律在活动续档案中给出实际候选行。 -/
theoremₛ Stacking_actual_activation_stage_rule_d.candidate_row_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (rule : Stacking_actual_activation_stage_rule_d θ G σ r ζ) :
    Stacking_activation_candidate_row_d G σ r ζ := by
  obtain_dep ⟨a, X, E, q, Y, A, _, entry, code, _, _, rE, _, _, _⟩ :=
    rule.preserves_activation_l Z step
  exact ⟨rule.stage_bounds_l.2, q, (fun i : Fin 3 => [a, X, E].get i),
    entry, code, rE⟩

/-- 激活顶行不属于激活前的被动谓词。若它属于 `P`，被动截取会给出一个低于
    `η` 的同坐标行，与顶行在高度 `η` 的唯一性矛盾。 -/
theoremₛ Stacking_limit_activation_d.previous_passive_excludes_top_l
    {ξ F σ τ B b N P η κ H p s r V : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V) :
    ¬ M.mem r P := by
  intro rP
  obtain_dep ⟨_, i, iη, _, _, row⟩ := (step.passive_rows r).mp rP
  have same := step.top_code.unique_l row
  exact KP.mem_irrefl_d (ZF.modelsKP Z) η (same.1.symm ▸ iη)

/-- 从一条精确的原激活规则取得非空候选集，再取出最小候选阶段。

`origin` 只是某一条真实 successor 或稳定 limit 规则，不是最小候选假设。
结论另外给出 `ζ = ζ₀ ∨ ζ ∈ ζ₀`，说明最小阶段可以早于这条原始规则所在的
阶段。主动主行 `s` 属于阶段 `σ`，后续被动行 `q` 属于最小阶段 `ζ`；两者不
互换。初始被动阶段 `ξ` 由顶行不属于 `P` 排除在候选集之外。 -/
theoremₛ stacking_certified_activation_stage_collection_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ₀ : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (continuation : Stacking_real_continuation_archive_d Z τ B θ G)
    (origin : Stacking_actual_activation_stage_rule_d θ G σ r ζ₀)
    (stageRules : ∀ δ, M.mem δ θ →
      Stacking_activation_candidate_row_d G σ r δ →
      Stacking_actual_activation_stage_rule_d θ G σ r δ) :
    ∃ candidates ζ,
      M.MemberSubset candidates θ ∧
      (∀ δ, M.mem δ candidates ↔
        M.mem δ θ ∧ Stacking_activation_candidate_row_d G σ r δ) ∧
      M.mem ζ θ ∧ M.mem ζ candidates ∧
      (∀ δ, M.mem δ candidates → ζ = δ ∨ M.mem ζ δ) ∧
      (ζ = ζ₀ ∨ M.mem ζ ζ₀) ∧
      M.mem σ ζ ∧
      ¬ M.mem r P ∧
      ¬ M.mem ξ candidates ∧
      ∃ a X E q Y A,
        Rd_entry_d σ s G ∧
        KPair_d M s p r ∧
        Rd_entry_d ζ q G ∧
        Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q ∧
        Ja_value_d E a X ∧ Ra_cut_d E Y A ∧
        M.mem r E ∧ M.mem r Y ∧ M.mem H Y ∧ Rd_triple_d r η κ H := by
  obtainₛ candidates, candidateMem :=
    ⟪δ ∈ θ | Stacking_activation_candidate_row_d(G, σ, r, δ)⟫
  have inside : M.MemberSubset candidates θ := by
    intro δ hδ
    exact ((candidateMem δ).mp hδ).1
  have rules : ∀ δ, M.mem δ candidates →
      Stacking_actual_activation_stage_rule_d θ G σ r δ := by
    intro δ hδ
    obtain_dep ⟨δθ, row⟩ := (candidateMem δ).mp hδ
    exact stageRules δ δθ row
  have originBounds := origin.stage_bounds_l
  have originCandidate : Stacking_activation_candidate_row_d G σ r ζ₀ :=
    origin.candidate_row_l Z step
  have ζ₀candidates : M.mem ζ₀ candidates :=
    (candidateMem ζ₀).mpr ⟨originBounds.1, originCandidate⟩
  have witness : ∃ δ, M.mem δ candidates := ⟨ζ₀, ζ₀candidates⟩
  have previousExcluded : ¬ M.mem r P :=
    step.previous_passive_excludes_top_l Z
  have passiveStageExcluded : ¬ M.mem ξ candidates := by
    intro hξ
    obtain_dep ⟨_, row⟩ := (candidateMem ξ).mp hξ
    obtain_dep ⟨_, oldRow, v, entry, code, rE⟩ := row
    have ξσ : M.mem ξ σ := step.next.predecessor_mem
    have στ : M.mem σ τ := step.length.predecessor_mem
    have ξτ : M.mem ξ τ := step.sequence.1.transitive σ στ ξ ξσ
    have pB : Rd_entry_d ξ oldRow B :=
      ((continuation.extension.2 ξ oldRow).mpr ⟨ξτ, entry⟩)
    have ps : oldRow = p := step.sequence.2.1.2 ξ oldRow p pB step.passive_entry
    subst oldRow
    have vEq : v = (fun i : Fin 3 => [b, N, P].get i) :=
      rt_tuple_inj_l code step.passive_code
    have hE : v 2 = P := by simpa using congrFun vEq 2
    exact previousExcluded (hE ▸ rE)
  obtain_dep ⟨ζ, ζθ, ζcandidates, least, a, X, E, q, Y, A,
    activeInG, activeCode, storedEntry, code, level, cut, rE, rY, hY, top⟩ :=
    stacking_least_actual_activation_readback_l Z step continuation inside rules witness
  have leastOrigin : ζ = ζ₀ ∨ M.mem ζ ζ₀ := least ζ₀ ζ₀candidates
  exact ⟨candidates, ζ, inside, candidateMem, ζθ, ζcandidates, least,
    leastOrigin, (rules ζ ζcandidates).stage_bounds_l.2,
    previousExcluded, passiveStageExcluded,
    a, X, E, q, Y, A, activeInG, activeCode, storedEntry, code, level,
    cut, rE, rY, hY, top⟩

/-- 首个新存储阶段的实际消费者：若每个这样的后续被动截取都不含图 `H`，
    则最小候选阶段给出矛盾。 -/
theoremₛ stacking_certified_first_new_stage_contradicts_missing_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ₀ : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (continuation : Stacking_real_continuation_archive_d Z τ B θ G)
    (origin : Stacking_actual_activation_stage_rule_d θ G σ r ζ₀)
    (stageRules : ∀ δ, M.mem δ θ →
      Stacking_activation_candidate_row_d G σ r δ →
      Stacking_actual_activation_stage_rule_d θ G σ r δ)
    (absent : ∀ ζ a X E q Y A,
      Rd_entry_d ζ q G →
      Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q →
      Ja_value_d E a X → Ra_cut_d E Y A →
      ¬ M.mem H Y) : False := by
  obtain_dep ⟨candidates, ζ, inside, candidateMem, ζθ, ζcandidates, rest⟩ :=
    stacking_certified_activation_stage_collection_l Z step continuation origin stageRules
  have rule : Stacking_actual_activation_stage_rule_d θ G σ r ζ :=
    stageRules ζ ζθ ((candidateMem ζ).mp ζcandidates).2
  exact stacking_actual_activation_contradicts_missing_l Z step rule (absent ζ)

end YesMetaZFC.SetTheory.InnerModel.Stacking
