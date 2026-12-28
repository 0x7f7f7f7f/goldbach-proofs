import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstMovementPrefixExtension.CoverComparisonCriticalExtension
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion

/-! # 比较左腿的原后继行

左腿的普通树只使用当前阶段之前的限制表。下一行的模型、箭头和操作
由完整比较表读出。普通树与原表的后继限制共享这些数据。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从已是普通树的原限制出发，以比较表实际给出的后继行扩张左腿。
    同时构造包含该行的原 phalanx 限制，并在两份新表兑现同一施加步骤。 -/
theoremₛ js_cover_comparison_left_tree_extension_l
    {ω a β T Q G E A K N L D c s i T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ : M.Domain}
    (comparison : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (before : Js_phalanx_restriction_d s T Q G E A K N L D T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (left : It_tree_d Z ω c s T₀ Q₀ G₀ E₀)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (step : It_step_d Z ω T Q G E i s)
    (sources : ∀ node code, Rd_entry_d node code Q → It_source_d Z ω code)
    (hs : M.mem s β) (ha : M.mem a s) (succ : M.SuccessorOf s i) :
    ∃ v T₁ Q₁ G₁ E₁ v' T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ k b j p,
      It_tree_d Z ω c v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i k T₀ Q₀ G₀ E₀ v T₁ Q₁ G₁ E₁ ∧
      Js_phalanx_tables_d Z a v' T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ ∧
      Js_phalanx_restriction_d v' T Q G E A K N L D T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ ∧
      It_extension_d s i k T₀ Q₀ G₀ E₀ v' T₂ Q₂ G₂ E₂ ∧
      v = v' ∧
      Rd_entry_d s b Q₁ ∧ Rd_entry_d s b Q₂ ∧
      It_map_d G₁ k s j ∧ It_map_d G₂ k s j ∧
      Rd_entry_d i p E₁ ∧ Rd_entry_d i p E₂ ∧
      It_step_d Z ω T₂ Q₂ G₂ E₂ i s := by
  obtain_dep ⟨k, owner, parent, b, j, p, pred, ownerRow, parentRow, newRow, edge, move, valid⟩ := step
  have owner₀ := (before.model i owner).mpr ⟨succ.predecessor_mem, ownerRow⟩
  have parent₀ := (before.model k parent).mpr ⟨pred.1, parentRow⟩
  obtain_dep ⟨X, R, _, _, _, parentModel, _, _⟩ := (sources k parent parentRow).objects
  have bSource := sources s b newRow
  obtain_dep ⟨Y, S, _, _, _, newModel, _, _⟩ := bSource.objects
  have arrow := maps.typed k s j parent X R b Y S edge parentRow newRow parentModel newModel
  obtain_dep ⟨v, T₁, Q₁, G₁, E₁, hv, normal, orderRead, modelRead, mapRead, moveRead, edge₁⟩ :=
    it_tree_extend_l Z left succ owner₀ parent₀ parentModel newModel arrow bSource valid
  have extension : It_extension_d s i k T₀ Q₀ G₀ E₀ v T₁ Q₁ G₁ E₁ :=
    ⟨hv, orderRead, fun t d old => (modelRead t d).mpr (Or.inl old), mapRead,
      fun t x old => (moveRead t x).mpr (Or.inl old),
      fun t x different => (moveRead t x).trans
        ⟨fun row => row.elim id (fun added => (different added.1).elim), Or.inl⟩⟩
  obtain_dep ⟨v', T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, D₂, next, after, nextPred, nextExtension⟩ :=
    before.extend_through_successor_l Z comparison hs ha succ pred
  have sameStage := Structure.SuccessorOf.eq Z.1 hv nextExtension.1
  have sv' := nextExtension.1.predecessor_mem
  have b₁ : Rd_entry_d s b Q₁ := (modelRead s b).mpr (Or.inr ⟨rfl, rfl⟩)
  have p₁ : Rd_entry_d i p E₁ := (moveRead i p).mpr (Or.inr ⟨rfl, rfl⟩)
  have b₂ := (after.model s b).mpr ⟨sv', newRow⟩
  have j₂ := (after.map k s j).mpr ⟨sv', edge⟩
  have p₂ := (after.move i p).mpr ⟨⟨s, sv', succ⟩, move⟩
  have step₂ : It_step_d Z ω T₂ Q₂ G₂ E₂ i s :=
    ⟨k, owner, parent, b, j, p, nextPred, nextExtension.2.2.1 i owner owner₀,
      nextExtension.2.2.1 k parent parent₀, b₂, j₂, p₂, valid⟩
  exact ⟨v, T₁, Q₁, G₁, E₁, v', T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, D₂, k, b, j, p,
    normal, extension, next, after, nextExtension, sameStage, b₁, b₂, edge₁, j₂, p₁, p₂, step₂⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
