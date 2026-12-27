import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementUniqueness

/-! # 上下替换的同一有限分解

从上方原型的活动载荷确定分解路径。用原反射图，在该路径的每一条边上
读回下方活动载荷与同一临界点编号，供按逆序构造 Q 与 S 的超幂使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 特殊原型的前驱和原反射对给出一次分解，逐步返回两侧原扩张子的载荷。
    终止时两侧使用同一下标，从而共用预鼠原型所在的基点。 -/
theoremₛ js_cover_replacement_decompose_pairs_l
    {ω α B C E C' E' r X Y β : M.Domain}
    (hw : M.IsOmega ω) (βa : M.mem β α)
    (lowerCards : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) C α) (upperCards : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C' α)
    (upperMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E') (reflection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) r X Y)
    (images : ∀ i κ, Rd_entry_d i κ C → ∃ κ', Rd_entry_d i κ' C' ∧ Rd_entry_d κ κ' r)
    (special : ∀ b, M.mem b α → ¬ M.mem b B → ∃ c, Js_cover_replacement_edge_d C' E' b c)
    (copies : ∀ b, M.mem b α → ¬ M.mem b B →
      ∃ p κ L F p' κ' L' F', Rd_entry_d b p E ∧ It_payload_d p κ L F ∧
        Rd_entry_d b p' E' ∧ It_payload_d p' κ' L' F' ∧
        Rd_entry_d κ κ' r ∧ Rd_entry_d L L' r ∧ Rd_entry_d F F' r) :
    ∃ T k n G, Js_cover_replacement_table_d Z α B C' E' T ∧
      Js_cover_replacement_run_d Z ω α B T β k n G ∧
      (∀ k' n' G', Js_cover_replacement_run_d Z ω α B T β k' n' G' → k = k' ∧ n = n' ∧ G = G') ∧
      (∀ i j b c, M.mem i j → Rd_entry_d i b G → Rd_entry_d j c G → M.mem c b) ∧
      ∀ i j b c, M.SuccessorOf j i → Rd_entry_d i b G → Rd_entry_d j c G →
        M.mem c b ∧ ∃ p κ L F p' κ' L' F',
          Rd_entry_d b p E ∧ It_payload_d p κ L F ∧ Rd_entry_d c κ C ∧
          Rd_entry_d b p' E' ∧ It_payload_d p' κ' L' F' ∧ Rd_entry_d c κ' C' ∧
          Rd_entry_d κ κ' r ∧ Rd_entry_d L L' r ∧ Rd_entry_d F F' r := by
  obtain_dep ⟨T, table⟩ := js_cover_replacement_table_l Z upperCards upperMoves special
  obtain_dep ⟨k, n, G, run⟩ := table.decomposition_l Z hw βa
  refine ⟨T, k, n, G, table, run, fun _ _ _ other => run.unique_l Z other table hw,
    run.decreasing_l Z table hw upperCards.1.1.1, ?_⟩
  intro i j b c succ bi cj
  obtain ⟨active, row, edge⟩ := run.edge_l Z table hw succ bi cj
  obtain_dep ⟨p, κ, L, F, p', κ', L', F', lo, lower, up, upper, crit, len, map⟩ :=
    copies b (run.graph.output_mem_of_pairMember bi) active
  obtain ⟨_, cCard, data⟩ := table.reflected_edge_l Z lowerCards upperCards.1.1.2.1 reflection
    images upperMoves row active lo lower ⟨p', κ', L', F', up, upper, crit, len, map⟩
  obtain ⟨q, κ₁, L₁, E₁, uq, payload, cCard', κr, Lr, Fr⟩ := data
  exact ⟨edge.1, p, κ, L, F, q, κ₁, L₁, E₁, lo, lower, cCard, uq, payload, cCard', κr, Lr, Fr⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
