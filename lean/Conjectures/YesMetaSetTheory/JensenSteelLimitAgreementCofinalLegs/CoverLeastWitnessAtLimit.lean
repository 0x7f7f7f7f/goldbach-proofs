import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxHeightInduction.PhalanxPrefixHeightInduction
import Conjectures.YesMetaSetTheory.JensenSteelLimitAgreementCofinalLegs.LocalCorePaddingPrefix

/-! # Claim 5.4 的最短正常树极限步

本文件证明极限步中可由实际覆盖和直极限得到的部分。下阈值处的原模型
已经与背景模型一致，且通向极限模型的入腿固定该阈值以下的所有对象；余尾性
于是把逐层一致传到极限阈值。文件不把极限阈值处的一致作为前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个载体在给定阈值以下的逐层一致。 -/
def Js_least_witness_agrees_d (W Y κ : M.Domain) : Prop :=
  ∀ x, M.mem x κ → (M.mem x W ↔ M.mem x Y)

/-- 一个下阈值原模型及其通向极限模型的实际固定入腿。 -/
structure Js_least_witness_limit_leg_d
    (ω δ T Q G d Y V W ξ i model X S incoming : M.Domain) : Prop where
  row : Rd_entry_d i model Q
  lower : Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X S
  incoming_edge : It_map_d G i δ incoming
  incoming_map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming
  threshold_closed : ∀ y, M.mem y ξ → M.mem y X
  agreement : ∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X)
  incoming_fixed : ∀ x, M.mem x ξ → Rd_entry_d x x incoming

/-- 原最短树前缀系统在极限高度处的实际图形。这里只有实际图形、覆盖和
    下阈值腿；没有极限阈值处的一致，也没有完整正常树或可迭代性结论。 -/
structure Js_least_witness_limit_system_d
    (ω α δ T Q G d Y V κ Ξ W : M.Domain) : Prop where
  row : Rd_entry_d δ d Q
  target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V
  diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G
  limit_mem : M.mem δ α
  coverage : It_limit_d T Q G δ
  cofinal_above : ∀ x, M.mem x κ → ∃ ξ, M.mem ξ Ξ ∧ M.mem x ξ
  legs : ∀ ξ, M.mem ξ Ξ → ∃ i model X S incoming,
    Js_least_witness_limit_leg_d Z ω δ T Q G d Y V W ξ i model X S incoming

/-- 从原正常树在极限节点处的实际图形和覆盖读取极限系统；不读取或假设
    极限阈值处的一致。 -/
theoremₛ js_least_witness_limit_system_of_tree_l
    {ω c α δ T Q G E d Y V κ Ξ W : M.Domain}
    (tree : It_tree_core_d Z ω c α T Q G E)
    (hδ : M.mem δ α) (limit : M.IsLimitOrdinal δ)
    (row : Rd_entry_d δ d Q) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V)
    (cofinal_above : ∀ x, M.mem x κ → ∃ ξ, M.mem ξ Ξ ∧ M.mem x ξ)
    (legs : ∀ ξ, M.mem ξ Ξ → ∃ i model X S incoming,
      Js_least_witness_limit_leg_d Z ω δ T Q G d Y V W ξ i model X S incoming) :
    Js_least_witness_limit_system_d Z ω α δ T Q G d Y V κ Ξ W := by
  exact ⟨row, target, tree.diagram, hδ, tree.limits δ hδ limit,
    cofinal_above, legs⟩

/-- 余尾的下阈值一致加固定入腿，给出极限模型在 κ 以下的一致。 -/
theoremₛ js_least_witness_limit_agreement_l
    {ω δ T Q G d Y V W κ Ξ : M.Domain}
    (cofinal_above : ∀ x, M.mem x κ → ∃ ξ, M.mem ξ Ξ ∧ M.mem x ξ)
    (legs : ∀ ξ, M.mem ξ Ξ → ∃ i model X S incoming,
      Js_least_witness_limit_leg_d Z ω δ T Q G d Y V W ξ i model X S incoming) :
    Js_least_witness_agrees_d W Y κ := by
  intro x hx
  obtain ⟨ξ, hξ, hxξ⟩ := cofinal_above x hx
  obtain ⟨i, model, X, S, incoming, leg⟩ := legs ξ hξ
  constructor
  · intro hxW
    have hxX : M.mem x X := (leg.agreement x hxξ).mp hxW
    obtain ⟨y, hy, hxy⟩ := leg.incoming_map.1.1.2.2 x hxX
    have yEq : y = x :=
      leg.incoming_map.1.1.1.2 x y x hxy (leg.incoming_fixed x hxξ)
    exact yEq ▸ hy
  · intro hxY
    have hxX : M.mem x X := leg.threshold_closed x hxξ
    exact (leg.agreement x hxξ).mpr hxX

/-- 实际 `It_limit_d` 覆盖经直极限定理给出目标模型；模型码单值性把该目标
    识别为前缀系统中的顶模型，再应用余尾一致引理。 -/
theoremₛ Js_least_witness_limit_system_d.direct_limit_agreement_l
    {ω α δ T Q G d Y V κ Ξ W : M.Domain}
    (system : Js_least_witness_limit_system_d Z ω α δ T Q G d Y V κ Ξ W) :
    Js_least_witness_agrees_d W Y κ := by
  obtain ⟨d', Y', V', _, _, _, _, _, _, _, row', model', _⟩ :=
    it_branch_limit_l Z system.diagram system.limit_mem system.coverage
  have sameCode : d' = d :=
    system.diagram.model_function.2 δ d' d row' system.row
  subst d'
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model' system.target
  exact js_least_witness_limit_agreement_l Z system.cofinal_above system.legs

/-- 从原 phalanx 的精确先行部分产生一个下阈值极限腿。 -/
theoremₛ js_least_witness_limit_leg_of_prefix_l
    {ω a s T Q G E A K N L D ξ i β model X S incoming d Y V W : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (prefixHeight : M.mem β s) (afterRoots : M.mem a β) (inside : M.mem i β)
    (row : Rd_entry_d i model Q) (lower : Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X S)
    (incoming_edge : It_map_d G i s incoming)
    (incoming_map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming)
    (closed : ∀ y, M.mem y ξ → M.mem y X)
    (agreement : ∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X))
    (fixed : ∀ x, M.mem x ξ → Rd_entry_d x x incoming) :
    ∃ U Q' G' E' A' K' N' L' D',
      Js_phalanx_tables_d Z a β U Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d β T Q G E A K N L D U Q' G' E' A' K' N' L' D' ∧
      Rd_entry_d i model Q' ∧
      Js_least_witness_limit_leg_d Z ω s T Q G d Y V W ξ i model X S incoming := by
  obtain_dep ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ :=
    tree.prefix_l Z prefixHeight afterRoots
  refine ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut,
    (cut.model i model).mpr ⟨inside, row⟩, ?_⟩
  exact ⟨row, lower, incoming_edge, incoming_map, closed, agreement, fixed⟩

/-- 完全由 padding 和极限组成的被动枝读取原根模型；该证书是极限顶被动时
    的直接消费者。 -/
theoremₛ js_least_witness_limit_passive_branch_l
    {ω zero c γ T Q G E k a W R X P : M.Domain}
    (tree : It_tree_core_d Z ω c γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (parentRow : Rd_entry_d k a Q) (parent : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (tx : M.TransitiveSet X)
    (noActive : ∀ {v j r b a d e p}, Rd_entry_d v k T → M.SuccessorOf v j →
      It_pred_d T r v → Rd_entry_d j b Q → Rd_entry_d r a Q → Rd_entry_d v d Q →
      It_map_d G r v e → Rd_entry_d j p E → It_active_d Z ω b a d e p → False) :
    a = c ∧ ∃ u, It_map_d G zero k u ∧ ∀ x, M.mem x W → Rd_entry_d x x u := by
  exact js_local_core_padding_prefix_identity_l Z tree empty root tw parentRow parent tx noActive

/-- 从实际活动顶边和新鲜操作构造一次后继的完整原始证书：扩展几何、操作列
    和 `It_step_d` 同时保留。 -/
theoremₛ js_least_witness_active_successor_l
    {ω α ξ k T Q G E β U Q' G' c d b j p : M.Domain}
    (extension : It_extension_d α ξ k T Q G E β U Q' G' E)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (fresh : ∀ x, ¬ Rd_entry_d ξ x E)
    (pred : It_pred_d U k α)
    (sourceRow : Rd_entry_d ξ c Q')
    (parentRow : Rd_entry_d k d Q')
    (targetRow : Rd_entry_d α b Q')
    (edge : It_map_d G' k α j)
    (active : It_active_d Z ω c d b j p) :
    ∃ E', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' ∧
      (∀ i x, Rd_entry_d i x E' ↔ Rd_entry_d i x E ∨ i = ξ ∧ x = p) ∧
      It_step_d Z ω U Q' G' E' ξ α ∧
      It_extension_d α ξ k T Q G E β U Q' G' E' := by
  obtain ⟨E', movedFunction, read⟩ := it_move_push_l (ZF.modelsKP Z) moveFunction fresh
  have moved : Rd_entry_d ξ p E' := (read ξ p).mpr (Or.inr ⟨rfl, rfl⟩)
  have step : It_step_d Z ω U Q' G' E' ξ α :=
    ⟨k, c, d, b, j, p, pred, sourceRow, parentRow, targetRow, edge, moved, Or.inr active⟩
  refine ⟨E', movedFunction, read, step, ?_⟩
  refine ⟨extension.1, extension.2.1, extension.2.2.1, extension.2.2.2.1,
    (fun i x entry => (read i x).mpr (Or.inl entry)), ?_⟩
  intro i x hi
  constructor
  · intro hix
    rcases (read i x).mp hix with old | ⟨rfl, rfl⟩
    · exact (extension.2.2.2.2.2 i x hi).mp old
    · exact (hi rfl).elim
  · intro old
    exact (read i x).mpr (Or.inl ((extension.2.2.2.2.2 i x hi).mpr old))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
