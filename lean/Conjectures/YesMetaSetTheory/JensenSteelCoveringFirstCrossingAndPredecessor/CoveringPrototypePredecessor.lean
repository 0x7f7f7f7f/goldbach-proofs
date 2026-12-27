import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringFirstCrossing
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound

/-! # 首越点表在原型 phalanx 中的两处用途

原枝上到达 η(β) 的以前操作不能越过 κβ。追加 κ_α 后，临界点为
κβ 的新操作按原最早交换法则落在同一 η(β)。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 5.9 之前的原枝支撑界。从树边读出原活动阶段严格早于 η(β)，
    再用同一首越点图排除过大的 ν。 -/
theoremₛ Js_cover_cut_tables_d.branch_support_le_l
    {α s t C E N Q H A B T β i r j p κ κ₀ ℓ F ν : M.Domain}
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B) (order : It_order_d s T)
    (cards : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (select : Rd_entry_d β i H) (card : Rd_entry_d β κ C)
    (stage : M.SuccessorOf r j) (branch : Rd_entry_d r i T)
    (move : Rd_entry_d j p E) (payload : It_payload_d p κ₀ ℓ F) (row : Rd_entry_d j ν N)
    (oκ : M.IsOrdinal κ) (oν : M.IsOrdinal ν) : ν = κ ∨ M.mem ν κ := by
  obtain_dep ⟨_, κ', card', first⟩ := (cuts.crossing β i).mp select
  have eq := cards.2 β κ' κ card' card
  subst κ'
  have ji : M.mem j i := by
    rcases order.forward r i branch with eq | ri
    · exact eq ▸ stage.predecessor_mem
    · exact (order.ordinal.mem (order.bound r i branch).2).transitive r ri j stage.predecessor_mem
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oν oκ with eq | small | large
  · exact Or.inl eq
  · exact Or.inr small
  · exact (first.2 j ji ⟨p, κ₀, ℓ, F, ν, move, payload, row, large⟩).elim

/-- 追加反射模型的根以后，临界点为 κβ 的实际操作仍从 η(β) 回返。
    取得同一 β 的 λβ 和 η(β) 处的原模型码，作为后续最早投影初段的输入。 -/
theoremₛ Js_cover_cut_tables_d.appended_predecessor_l
    {α s t C E N Q H A B T' E' N' β i j r p κ ℓ F κα : M.Domain}
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (cards : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (select : Rd_entry_d β i H) (card : Rd_entry_d β κ C)
    (past : M.mem t j) (oj : M.IsOrdinal j) (κκα : M.mem κ κα)
    (prefixRows : ∀ h ν, M.mem h t → (Rd_entry_d h ν N' ↔ Rd_entry_d h ν N ∧
      ∃ q k L F', Rd_entry_d h q E ∧ It_payload_d q k L F'))
    (atTip : Rd_entry_d t κα N') (stage : M.SuccessorOf j r)
    (move : Rd_entry_d r p E') (payload : It_payload_d p κ ℓ F)
    (firstExchange : Js_first_exchange_d T' E' N') :
    It_pred_d T' i j ∧ ∃ lam c, Rd_entry_d β lam A ∧ Js_cover_next_cardinal_d C β lam ∧
      Rd_entry_d β c B ∧ Rd_entry_d i c Q := by
  obtain_dep ⟨βα, κ', card', first⟩ := (cuts.crossing β i).mp select
  have eq := cards.2 β κ' κ card' card
  subst κ'
  have ij : M.mem i j := first.1.elim (fun h => oj.transitive t past i h.1)
    (fun eq => eq.symm ▸ past)
  have crossing : ∃ ν, Rd_entry_d i ν N' ∧ M.mem κ ν := by
    rcases first.1 with ⟨it, p₀, κ₀, ℓ₀, F₀, ν, old, data, row, large⟩ | rfl
    · exact ⟨ν, (prefixRows i ν it).mpr ⟨row, p₀, κ₀, ℓ₀, F₀, old, data⟩, large⟩
    · exact ⟨κα, atTip, κκα⟩
  have earlier h ν (hi : M.mem h i) (row : Rd_entry_d h ν N') (large : M.mem κ ν) : False := by
    have ht : M.mem h t := first.1.elim (fun b => (oj.mem past).transitive i b.1 h hi)
      (fun eq => eq ▸ hi)
    obtain_dep ⟨old, q, k, L, F', ext, data⟩ := (prefixRows h ν ht).mp row
    exact first.2 h hi ⟨q, k, L, F', ν, ext, data, old, large⟩
  have pred := (firstExchange r j p κ ℓ F stage move payload i ij).mpr ⟨crossing, earlier⟩
  obtain_dep ⟨lam, lamRow⟩ := (cuts.next_domain β).mp βα
  obtain_dep ⟨c, cRow⟩ := (cuts.model_domain β).mp βα
  obtain_dep ⟨i', selected', old⟩ := (cuts.model β c).mp cRow
  have same := cuts.crossing_table.1.2 β i' i selected' select
  exact ⟨pred, lam, c, lamRow, ((cuts.next_cardinal β lam).mp lamRow).2, cRow, same ▸ old⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
