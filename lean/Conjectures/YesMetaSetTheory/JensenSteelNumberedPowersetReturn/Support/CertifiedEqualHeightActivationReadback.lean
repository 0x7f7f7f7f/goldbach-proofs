import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedFirstMissingActivation
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedLimitAbsorption

/-! # 内部等高分支的真实档案首编码与激活顶行追踪

Lemma 2.12 在极限阶段加入顶扩张子后得到 `N_{ξ*+1} ◁ K^c`，再由
`ρ₁ < α` 推出 `α` 不是基数。当前接口只生产长度 `ξ+2` 的人工阶段证据表，
不能把它当作后续真实构造的全档案。本模块因此只证明两个可检查的子义务：
从原构造档案提取真实首编码，并在独立的真实续档案中追踪相邻主动主行与
激活顶三元组。

这里不使用 `ja_value_unique_l` 从同载体反推谓词相等，也不假设吸收、整段
成员包含、后续被动截取或严格后继基数界。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原构造档案的保留性质取得选定的真实原阶段编码。

该行直接来自 `Stacking_limit_archive_d.retained`，不是激活证据表 `B` 的
人工尾行。它记录真实阶段 `i`、原二元组码 `v`、该层的 Jensen 宏与载体，
以及原谓词在该初段上的成员读回。 -/
theoremₛ stacking_original_stage_first_encoding_l
    {ξ F θ N E β X : M.Domain}
    (archive : Stacking_limit_archive_d ξ F θ N E)
    (βθ : M.mem β θ) (level : Ja_value_d E β X) :
    ∃ i p v, M.mem i ξ ∧ Rd_entry_d i p F ∧ Rt_tuple_d (n := 2) v p ∧
      M.IsOrdinal (v 0) ∧ M.mem β (v 0) ∧
      Ja_value_d (v 2) (v 0) (v 1) ∧
      ∀ x, M.mem x X → (M.mem x E ↔ M.mem x (v 2)) := by
  obtain_dep ⟨i, iξ, tail⟩ := archive.retained β βθ X level
  obtain_dep ⟨p, v, row, code, ord, below, stage, same⟩ := tail i iξ (.inl rfl)
  exact ⟨i, p, v, iξ, row, code, ord, below, stage, same⟩

/-- 激活证据表之后的独立真实续档案。

`extension` 只说明人工证据表 `B` 是真实档案 `G` 的长度 `τ` 初段；它不把
`B` 本身声称为完整档案。后续主行必须实际出现在 `G` 中。 -/
structure Stacking_real_continuation_archive_d
    (τ B θ G : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) G θ
  extension : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) B G τ

/-- 真实续档案中第一个仍编码激活顶三元组的主动主行。

被动码可以改变；`active_code` 只精确解码出某个被动码与同一个顶行 `r`。
这是后续逐行替换可以消费的原档案事实，不是后续谓词成员包含。 -/
structure Stacking_first_continuation_active_row_d
    (G σ ζ q r : M.Domain) : Prop where
  after_active : ζ = σ ∨ M.mem σ ζ
  entry : Rd_entry_d ζ q G
  active_code : ∃ passive, KPair_d M q passive r

/-- 在真实续档案中同时追踪激活主动主行和第一个续主行。

结论给出激活主行 `s` 在真实档案 `G` 中的原条目、续主行 `q` 的真实阶段、
两阶段的先后关系、`q` 的主动码解码，以及顶三元组的真实坐标 `η, κ, H`。
尚未断言任何后续 Jensen 谓词包含 `r`。 -/
theoremₛ stacking_first_continuation_tracks_activation_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ q : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (continuation : Stacking_real_continuation_archive_d Z τ B θ G)
    (first : Stacking_first_continuation_active_row_d G σ ζ q r) :
    Rd_entry_d σ s G ∧ M.mem ζ θ ∧
      (ζ = σ ∨ M.mem σ ζ) ∧ Rd_entry_d ζ q G ∧
      (∃ passive, KPair_d M q passive r) ∧ Rd_triple_d r η κ H := by
  have activeInG : Rd_entry_d σ s G :=
    ((continuation.extension.2 σ s).mp step.active_entry).2
  have stageMem : M.mem ζ θ :=
    (continuation.sequence.2.2 ζ).mpr ⟨q, first.entry⟩
  exact ⟨activeInG, stageMem, first.after_active, first.entry,
    first.active_code, step.top_code⟩

/-- 若第一个续主行保留同一个被动码，则整个激活主动主行被逐码保留。

该结论只使用 `KPair_d` 的码唯一性，把续行 `q` 识别为流行 `s`；它不把
码识别误作后续谓词相等，也不产生被动截取。 -/
theoremₛ stacking_first_continuation_same_passive_preserves_row_l
    {ξ F σ τ B b N P η κ H p s r V θ G ζ q : M.Domain}
    (step : Stacking_limit_activation_d Z ξ F σ τ B b N P η κ H p s r V)
    (continuation : Stacking_real_continuation_archive_d Z τ B θ G)
    (entry : Rd_entry_d ζ q G) (code : KPair_d M q p r) :
    Rd_entry_d ζ s G ∧ M.mem ζ θ := by
  have same := kpair_unique_l M Z.1 code step.active_code
  have stageMem : M.mem ζ θ :=
    (continuation.sequence.2.2 ζ).mpr ⟨q, entry⟩
  exact ⟨by simpa [same] using entry, stageMem⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
