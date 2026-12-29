import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverLeastWitnessCanonicalCodeCarrier
import Conjectures.YesMetaSetTheory.JensenSteelLeastWitnessTerminalBranchGraph.CoverLeastWitnessTerminalBranchGraph

/-! # Claim 5.4：terminal 阈值反射与正常边界分支

本文件不把 `κ ∈ h` 当作 terminal 一致性的独立推论。阈值由真实低阈值最短
前缀反射。对单个阈值，某个更低阈值截点的长度已越过它，或低阈值截点的
长度在该极限阈值内共尾，都会给出所需长度界。

分支部分把尚未从正常性导出的 terminal 顺序反射压缩为 cut 边界上的两条
真实树边。后继步可由 `It_pred_d` 取得第一条边；极限步仍需直极限分支
证书。正常边界证书实际消费既有 terminal branch graph，产出共同分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 序数包含且不相等时，成员关系给出严格小于。 -/
theoremₛ js_least_witness_ordinal_mem_of_subset_l
    {κ h : M.Domain} (hκ : M.IsOrdinal κ) (hh : M.IsOrdinal h)
    (sub : M.MemberSubset κ h) (ne : κ ≠ h) : M.mem κ h := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hκ hh with eq | lt | gt
  · exact (ne eq).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (sub h gt)).elim

/-- 任一覆盖到更高阈值的见证，其树长至少为共同原树上的较低阈值最短树长。 -/
private theoremₛ js_least_witness_height_of_lower_cut_l
    {ω a s W β κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (lower : Js_least_witness_cut_d Z ω a s W β u w)
    (row : Js_cover_tree_row_d Z ω a s v)
    (cut : Js_cover_tree_restriction_d v u)
    (βκ : M.MemberSubset β κ)
    (witness : Js_least_witness_terminal_d Z ω W κ v) :
    M.MemberSubset (w 0) (v 0) := by
  obtain ⟨i, d, Y, R, last, modelRow, model, agreement⟩ := witness
  exact Js_least_witness_cut_d.height_le_l Z lower row cut
    ⟨i, d, Y, R, last, modelRow, model, fun x hx => agreement x (βκ x hx)⟩

/-- 一个已知的低阈值最短截点若越过 κ，任一 κ 见证也越过 κ。 -/
theoremₛ js_least_witness_threshold_of_prior_cut_l
    {ω a s W β κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (lower : Js_least_witness_cut_d Z ω a s W β u w)
    (βκ : M.MemberSubset β κ) (κw : M.mem κ (w 0))
    (row : Js_cover_tree_row_d Z ω a s v)
    (cut : Js_cover_tree_restriction_d v u)
    (witness : Js_least_witness_terminal_d Z ω W κ v) :
    M.mem κ (v 0) :=
  js_least_witness_height_of_lower_cut_l Z lower row cut βκ witness κ κw

/-- 对单个极限阈值 κ，若既有低阈值最短截点的长度在 κ 中共尾，
    任一 κ 的真实见证树长严格大于 κ，因为其长度是后继序数。 -/
theoremₛ js_least_witness_threshold_of_limit_prior_cofinal_l
    {ω a s W κ : M.Domain} {u v : Fin 11 → M.Domain}
    (limitκ : M.IsLimitOrdinal κ)
    (row : Js_cover_tree_row_d Z ω a s v)
    (cut : Js_cover_tree_restriction_d v u)
    (witness : Js_least_witness_terminal_d Z ω W κ v)
    (prior : ∀ ξ, M.mem ξ κ → ∃ β w, M.mem β κ ∧
      Js_least_witness_cut_d Z ω a s W β u w ∧ M.mem ξ (w 0)) :
    M.mem κ (v 0) := by
  have sub : M.MemberSubset κ (v 0) := by
    intro ξ hξ
    obtain ⟨β, w, hβκ, lower, ξw⟩ := prior ξ hξ
    exact js_least_witness_height_of_lower_cut_l Z lower row cut
      (limitκ.1.transitive β hβκ) witness ξ ξw
  obtain ⟨i, d, Y, R, last, _, _, _⟩ := witness
  have ne : κ ≠ v 0 := by
    intro eq
    have limitHeight : M.IsLimitOrdinal (v 0) := eq ▸ limitκ
    exact it_successor_not_limit_l Z.1
      (row.tree.order.ordinal.mem last.predecessor_mem) last limitHeight
  exact js_least_witness_ordinal_mem_of_subset_l Z limitκ.1 row.tree.order.ordinal sub ne

/-- terminal 顺序反射使较低截点的规范 terminal 分支包含在较高截点分支中。 -/
theoremₛ js_least_witness_terminal_branch_mono_l
    {ω a s W κ h i j b c : M.Domain} {u w : Fin 11 → M.Domain}
    (higher : Js_least_witness_cut_d Z ω a s W κ u w)
    (lasti : M.SuccessorOf h i) (lastj : M.SuccessorOf (w 0) j)
    (sub : M.MemberSubset h (w 0))
    (readb : ∀ x, M.mem x b ↔ M.mem x s ∧ Rd_entry_d x i (u 1))
    (readc : ∀ x, M.mem x c ↔ M.mem x s ∧ Rd_entry_d x j (u 1))
    (hij : Rd_entry_d i j (u 1)) : M.MemberSubset b c := by
  intro x hx
  obtain ⟨xs, hxi⟩ := (readb x).mp hx
  apply (readc x).mpr
  refine ⟨xs, ?_⟩
  have hxiW : Rd_entry_d x i (w 1) :=
    (higher.restriction.tables.order x i).mpr ⟨hxi, sub i lasti.predecessor_mem⟩
  have hijW : Rd_entry_d i j (w 1) :=
    (higher.restriction.tables.order i j).mpr ⟨hij, lastj.predecessor_mem⟩
  have hxjW := higher.row.tree.order.trans x i j hxiW hijW
  exact ((higher.restriction.tables.order x j).mp hxjW).1

/-- 两个真实截点在 terminal 顺序反射下给出一对共同兼容的有界分支。 -/
theoremₛ js_least_witness_two_cut_bounded_branch_l
    {ω a s W β κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (lower : Js_least_witness_cut_d Z ω a s W β u v)
    (higher : Js_least_witness_cut_d Z ω a s W κ u w)
    {i j : M.Domain} (lasti : M.SuccessorOf (v 0) i)
    (lastj : M.SuccessorOf (w 0) j)
    (sub : M.MemberSubset (v 0) (w 0)) (hij : Rd_entry_d i j (u 1)) :
    ∃ b c, It_branch_d (v 0) (v 1) b ∧ It_branch_d (w 0) (w 1) c ∧
      M.MemberSubset b c ∧
      (∀ x, M.mem x b ↔ M.mem x s ∧ Rd_entry_d x i (u 1)) ∧
      (∀ x, M.mem x c ↔ M.mem x s ∧ Rd_entry_d x j (u 1)) := by
  obtain ⟨b, branchB, readB, _⟩ := lower.terminal_branch_l Z lasti
  obtain ⟨c, branchC, readC, _⟩ := higher.terminal_branch_l Z lastj
  exact ⟨b, c, branchB, branchC,
    js_least_witness_terminal_branch_mono_l Z higher lasti lastj sub readB readC hij,
    readB, readC⟩

/-- 正常边界证书：低截点 terminal 经真实 cut 边界到达高截点 terminal。 -/
def Js_least_witness_normal_boundary_d (T h i j : M.Domain) : Prop :=
  Rd_entry_d i h T ∧ Rd_entry_d h j T

/-- 后继步的正常前驱关系补足正常边界的第一条边。 -/
theoremₛ js_least_witness_normal_boundary_of_pred_l
    {ω a s W κ h i j : M.Domain} {u w : Fin 11 → M.Domain}
    (higher : Js_least_witness_cut_d Z ω a s W κ u w)
    (pred : It_pred_d (w 1) i h) (edge : Rd_entry_d h j (w 1)) :
    Js_least_witness_normal_boundary_d (w 1) h i j := by
  have hmem : M.mem h (w 0) := (higher.row.tree.order.bound h j edge).1
  have himem : M.mem i (w 0) :=
    higher.row.tree.order.ordinal.transitive h hmem i pred.1
  have ih : Rd_entry_d i h (w 1) :=
    (pred.2 i).mpr (Or.inr (higher.row.tree.order.refl i himem))
  exact ⟨ih, edge⟩

/-- 正常边界证书沿原树传递性反射为 terminal tip 边。 -/
theoremₛ js_least_witness_tip_of_normal_boundary_l
    {ω a s W κ h i j : M.Domain} {u w : Fin 11 → M.Domain}
    (higher : Js_least_witness_cut_d Z ω a s W κ u w)
    (boundary : Js_least_witness_normal_boundary_d (w 1) h i j) :
    Rd_entry_d i j (u 1) := by
  have ij := higher.row.tree.order.trans i h j boundary.1 boundary.2
  exact ((higher.restriction.tables.order i j).mp ij).1

/-- 正常边界证书逐对反射 terminal tip，并实际消费既有 branch graph。 -/
theoremₛ Js_least_witness_cut_family_d.certified_branch_of_normal_boundary_l
    {ω a s F W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u)
    (normalBoundary : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {i j : M.Domain},
      Rd_entry_d n r F → Rd_entry_d m t F → Rt_tuple_d v r → Rt_tuple_d w t →
      M.SuccessorOf (v 0) i → M.SuccessorOf (w 0) j →
      M.MemberSubset (v 0) (w 0) → M.mem (v 0) (w 0) →
      Js_least_witness_normal_boundary_d (w 1) (v 0) i j) :
    ∃ U b, Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧ It_branch_d s (U 1) b := by
  apply source.certified_terminal_branch_union_l Z
  intro n r m t v w i j nr mt cv cw lasti lastj sub
  have lower := source.row_cut_l Z nr cv
  have higher := source.row_cut_l Z mt cw
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) lower.row.tree.order.ordinal
      higher.row.tree.order.ordinal with eq | lt | gt
  · have same : v = w := Js_cover_tree_restriction_d.unique_of_height_l Z
      lower.row higher.row lower.restriction higher.restriction eq
    subst w
    have ij : i = j := Structure.SuccessorOf.predecessor_eq Z.1
      (lower.row.tree.order.ordinal.mem lasti.predecessor_mem) lasti lastj
    subst j
    exact ((lower.restriction.tables.order i i).mp
      (lower.row.tree.order.refl i lasti.predecessor_mem)).1
  · exact js_least_witness_tip_of_normal_boundary_l Z higher
      (normalBoundary nr mt cv cw lasti lastj sub lt)
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) (w 0) (sub (w 0) gt)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
