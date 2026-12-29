import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedEqualHeightActivationReadback
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedLimitAbsorption

/-! # 认证激活在真实后续阶段中的局部保存

激活证据表的末行使用主动码 `KPair_d M s p r`；后续真实档案使用独立的
被动码 `Rt_tuple_d`。本模块不把两者混同，也不假设后续层已经存储顶行。
successor 规则给出一项真实截取，limit 规则给出原档案中的稳定初段；两者
都只用于证明激活顶行实际进入后续被动谓词，并读回其图坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 真实后续阶段对激活顶行的逐阶段认证。

`successor` 的 `A` 是实际前驱阶段留下的截取源，`cut` 把它读入新的被动
谓词 `E`。`limit` 的稳定初段必须来自原阶段档案 `G`；`liminf` 再把它
读入极限被动谓词 `E`。两个构造子都不含 `r ∈ E` 或 `H ∈ X` 的结论。
-/
inductive Stacking_actual_activation_stage_rule_d
    (θ G σ r ζ : M.Domain) : Prop where
  | successor {δ a X E q A : M.Domain} :
      M.mem ζ θ →
      M.mem δ θ →
      M.SuccessorOf ζ δ →
      M.mem σ ζ →
      Rd_entry_d ζ q G →
      Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q →
      Ja_value_d E a X →
      Ra_cut_d E X A →
      M.mem r A →
      Stacking_actual_activation_stage_rule_d θ G σ r ζ
  | limit {β X E q γ Y A : M.Domain} :
      M.mem ζ θ →
      M.IsLimitOrdinal ζ →
      M.mem σ ζ →
      Rd_entry_d ζ q G →
      Rt_tuple_d (fun i : Fin 3 => [β, X, E].get i) q →
      Ra_liminf_d ζ G β X E →
      Ra_stable_d ζ G γ Y A →
      M.mem r A →
      Stacking_actual_activation_stage_rule_d θ G σ r ζ

/-- 实际 successor 或 limit 规则保存激活顶行。

结论同时记录真实后续被动行、激活时的主动码、顶行在被动谓词中的成员性，
以及顶行和图 `H` 在真实读回载体中的成员性。这里没有使用完整吸收、后续
存储包含或 `read_in_extension_l` 的假设。
-/
theoremₛ Stacking_actual_activation_stage_rule_d.preserves_activation_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (rule : Stacking_actual_activation_stage_rule_d θ G σ r ζ) :
    ∃ a X E q Y A,
      KPair_d M s p r ∧
      Rd_entry_d ζ q G ∧
      Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q ∧
      Ja_value_d E a X ∧ Ra_cut_d E Y A ∧
      M.mem r E ∧ M.mem r Y ∧ M.mem H Y ∧ Rd_triple_d r η κ H := by
  let L := ZF.models_kpi_l Z
  have graphIn {Y : M.Domain} (tr : M.TransitiveSet Y) (rY : M.mem r Y) : M.mem H Y := by
    obtain_dep ⟨q, qCode, tag⟩ := step.top_code
    exact (qCode.mem_l M tr (tag.mem_l M tr rY).2).2
  cases rule with
  | @successor δ a X E q A _ _ _ _ entry code level cut rA =>
      obtain ⟨rX, rE⟩ := (ra_cut_iff_l.mp cut r).mp rA
      have hX := graphIn (ja_value_trans_l L level) rX
      exact ⟨a, X, E, q, X, A, step.active_code, entry, code, level, cut,
        rE, rX, hX, step.top_code⟩
  | @limit β X E q γ Y A _ _ _ entry code liminf stable rA =>
      obtain_dep ⟨_, level, cut⟩ := (liminf.2.2.1 γ Y A).mp stable
      obtain ⟨rY, rE⟩ := (ra_cut_iff_l.mp cut r).mp rA
      have hY := graphIn (ja_value_trans_l L level) rY
      exact ⟨β, X, E, q, Y, A, step.active_code, entry, code, liminf.2.1, cut,
        rE, rY, hY, step.top_code⟩

/-- 在真实候选阶段图中取最早阶段，并产出该阶段的非空激活保存律。

`candidates` 必须是从实际续档案读出的阶段集合，`rules` 为其中每阶段给出
上述 successor 或 limit 认证。最小性在 `candidates` 内取得；结论中的主动
主行仍属于真实档案 `G`，后续行则使用不同的被动码。
-/
theoremₛ stacking_least_actual_activation_readback_l
    {ξ F σ τ B b N P η κ H p s r V θ G candidates : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (continuation : Stacking_real_continuation_archive_d Z τ B θ G)
    (inside : M.MemberSubset candidates θ)
    (rules : ∀ δ, M.mem δ candidates →
      Stacking_actual_activation_stage_rule_d θ G σ r δ)
    (witness : ∃ δ, M.mem δ candidates) :
    ∃ ζ, M.mem ζ θ ∧ M.mem ζ candidates ∧
      (∀ δ, M.mem δ candidates → ζ = δ ∨ M.mem ζ δ) ∧
      ∃ a X E q Y A,
        Rd_entry_d σ s G ∧
        KPair_d M s p r ∧
        Rd_entry_d ζ q G ∧
        Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q ∧
        Ja_value_d E a X ∧ Ra_cut_d E Y A ∧
        M.mem r E ∧ M.mem r Y ∧ M.mem H Y ∧ Rd_triple_d r η κ H := by
  obtain_dep ⟨ζ, ζcandidates, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) witness
  have ζθ : M.mem ζ θ := inside ζ ζcandidates
  have first δ (hδ : M.mem δ candidates) : ζ = δ ∨ M.mem ζ δ := by
    rcases continuation.sequence.1.compare_eq_l Z.1 ζθ (inside δ hδ) with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (least δ hδ gt).elim
  obtain_dep ⟨a, X, E, q, Y, A, activeCode, entry, code, level, cut,
    rE, rY, hY, top⟩ := (rules ζ ζcandidates).preserves_activation_l Z step
  have activeInG : Rd_entry_d σ s G :=
    ((continuation.extension.2 σ s).mp step.active_entry).2
  exact ⟨ζ, ζθ, ζcandidates, first, a, X, E, q, Y, A, activeInG, activeCode,
    entry, code, level, cut, rE, rY, hY, top⟩

/-- 局部激活保存律的实际消费者：它与原档案的缺失事实冲突。

`absent` 只陈述真实读回载体不含图 `H`，不陈述任何后续谓词吸收或存储结论。
因此该定理给出的是 Lemma 2.12 证明所需的局部矛盾接口，而不是完整吸收。
-/
theoremₛ stacking_actual_activation_contradicts_missing_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (rule : Stacking_actual_activation_stage_rule_d θ G σ r ζ)
    (absent : ∀ a X E q Y A,
      Rd_entry_d ζ q G →
      Rt_tuple_d (fun i : Fin 3 => [a, X, E].get i) q →
      Ja_value_d E a X → Ra_cut_d E Y A →
      ¬ M.mem H Y) : False := by
  obtain_dep ⟨a, X, E, q, Y, A, _, entry, code, level, cut, _, _, hY, _⟩ :=
    rule.preserves_activation_l Z step
  exact absent a X E q Y A entry code level cut hY

end YesMetaZFC.SetTheory.InnerModel.Stacking
