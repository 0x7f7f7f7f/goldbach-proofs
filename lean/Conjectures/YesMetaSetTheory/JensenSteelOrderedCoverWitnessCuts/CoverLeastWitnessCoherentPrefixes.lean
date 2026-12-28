import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import Conjectures.YesMetaSetTheory.JensenSteelLimitAgreementCofinalLegs.CoverLeastWitnessAtLimit

/-! # Claim 5.4 的同树最短见证前缀

本文件只处理同一棵原 phalanx 树上的截取。两个独立给出的最短截点由良序
最小性具有相同高度；两次原表限制读回随后给出完整的逐列限制。较低阈值的
最短截点因此是任一较高阈值见证的原树前缀。共尾的最小截点还直接提供
`Js_least_witness_limit_system_d` 所需的实际入腿。

这里不证明不同迭代策略所选最短树之间的相容性；那是原文总陈述中由策略
保证的部分，不是同树截取引理的前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一原树上的两个有序截取可逐列复合。较短截点的每个原条目先读回
    原树，再按高度包含关系读回较长截点。 -/
theoremₛ Js_cover_tree_restriction_d.of_ordered_cuts_l
    {u v w : Fin 11 → M.Domain}
    (vu : Js_cover_tree_restriction_d v u)
    (wu : Js_cover_tree_restriction_d w u)
    (sub : M.MemberSubset (v 0) (w 0)) :
    Js_cover_tree_restriction_d v w := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    constructor
    · intro hij
      have old := (vu.tables.order i j).mp hij
      exact ⟨(wu.tables.order i j).mpr ⟨old.1, sub j old.2⟩, old.2⟩
    · rintro ⟨hij, hj⟩
      exact (vu.tables.order i j).mpr ⟨((wu.tables.order i j).mp hij).1, hj⟩
  · intro i c
    constructor
    · intro hic
      have old := (vu.tables.model i c).mp hic
      exact ⟨old.1, (wu.tables.model i c).mpr ⟨sub i old.1, old.2⟩⟩
    · rintro ⟨hi, hic⟩
      exact (vu.tables.model i c).mpr ⟨hi, ((wu.tables.model i c).mp hic).2⟩
  · intro i j f
    constructor
    · intro hf
      have old := (vu.tables.map i j f).mp hf
      exact ⟨old.1, (wu.tables.map i j f).mpr ⟨sub j old.1, old.2⟩⟩
    · rintro ⟨hj, hf⟩
      exact (vu.tables.map i j f).mpr ⟨hj, ((wu.tables.map i j f).mp hf).2⟩
  · intro i p
    constructor
    · intro hip
      have old := (vu.tables.move i p).mp hip
      obtain ⟨j, hj, step⟩ := old.1
      exact ⟨⟨j, hj, step⟩,
        (wu.tables.move i p).mpr ⟨⟨j, sub j hj, step⟩, old.2⟩⟩
    · rintro ⟨⟨j, hj, step⟩, hip⟩
      exact (vu.tables.move i p).mpr
        ⟨⟨j, hj, step⟩, ((wu.tables.move i p).mp hip).2⟩
  · intro j b
    constructor
    · intro hjb
      have old := (vu.tables.applied j b).mp hjb
      exact ⟨old.1, (wu.tables.applied j b).mpr ⟨sub j old.1, old.2⟩⟩
    · rintro ⟨hj, hjb⟩
      exact (vu.tables.applied j b).mpr ⟨hj, ((wu.tables.applied j b).mp hjb).2⟩
  · intro j k
    constructor
    · intro hjk
      have old := (vu.tables.degree j k).mp hjk
      exact ⟨old.1, (wu.tables.degree j k).mpr ⟨sub j old.1, old.2⟩⟩
    · rintro ⟨hj, hjk⟩
      exact (vu.tables.degree j k).mpr ⟨hj, ((wu.tables.degree j k).mp hjk).2⟩
  · intro i ν
    constructor
    · intro hiν
      have old := (vu.tables.nu i ν).mp hiν
      obtain ⟨j, hj, step⟩ := old.1
      exact ⟨⟨j, hj, step⟩,
        (wu.tables.nu i ν).mpr ⟨⟨j, sub j hj, step⟩, old.2⟩⟩
    · rintro ⟨⟨j, hj, step⟩, hiν⟩
      exact (vu.tables.nu i ν).mpr
        ⟨⟨j, hj, step⟩, ((wu.tables.nu i ν).mp hiν).2⟩
  · intro i lambdaValue
    constructor
    · intro exchangeRow
      have old := (vu.tables.lambda i lambdaValue).mp exchangeRow
      obtain ⟨j, hj, step⟩ := old.1
      exact ⟨⟨j, hj, step⟩,
        (wu.tables.lambda i lambdaValue).mpr ⟨⟨j, sub j hj, step⟩, old.2⟩⟩
    · rintro ⟨⟨j, hj, step⟩, exchangeRow⟩
      exact (vu.tables.lambda i lambdaValue).mpr
        ⟨⟨j, hj, step⟩, ((wu.tables.lambda i lambdaValue).mp exchangeRow).2⟩
  · intro i
    constructor
    · intro hi
      have old := (vu.tables.drop i).mp hi
      exact ⟨(wu.tables.drop i).mpr ⟨old.1, sub i old.2⟩, old.2⟩
    · rintro ⟨hi, hj⟩
      exact (vu.tables.drop i).mpr ⟨((wu.tables.drop i).mp hi).1, hj⟩
  · intro i A
    constructor
    · intro hiA
      have old := (vu.predicates i A).mp hiA
      exact ⟨old.1, (wu.predicates i A).mpr ⟨sub i old.1, old.2⟩⟩
    · rintro ⟨hi, hiA⟩
      exact (vu.predicates i A).mpr ⟨hi, ((wu.predicates i A).mp hiA).2⟩

/-- 后继长度树的末模型在其前驱节点。 -/
def Js_least_witness_terminal_d (ω W κ : M.Domain) (v : Fin 11 → M.Domain) : Prop :=
  ∃ i d Y R, M.SuccessorOf (v 0) i ∧ Rd_entry_d i d (v 2) ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y R ∧ Js_least_witness_agrees_d W Y κ

/-- 固定原树和阈值后的最短见证截点。`minimal` 排除同一原树的任一
    严格更短见证截点；它不比较不同策略产生的不同原树。 -/
structure Js_least_witness_cut_d
    (Z : M.Models ZF) (ω a s W κ : M.Domain)
    (u v : Fin 11 → M.Domain) : Prop where
  row : Js_cover_tree_row_d Z ω a s v
  restriction : Js_cover_tree_restriction_d v u
  witness : Js_least_witness_terminal_d Z ω W κ v
  minimal : ∀ (w : Fin 11 → M.Domain),
    Js_cover_tree_row_d Z ω a s w →
    Js_cover_tree_restriction_d w u →
    Js_least_witness_terminal_d Z ω W κ w →
    ¬ M.mem (w 0) (v 0)

/-- 同一原树、同一阈值的两个独立最短截点高度相同。 -/
theoremₛ Js_least_witness_cut_d.height_eq_l
    {ω a s W κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (cv : Js_least_witness_cut_d Z ω a s W κ u v)
    (cw : Js_least_witness_cut_d Z ω a s W κ u w) :
    v 0 = w 0 := by
  have ov := cv.row.tree.order.ordinal
  have ow := cw.row.tree.order.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov ow with eq | lt | gt
  · exact eq
  · exact (cw.minimal v cv.row cv.restriction cv.witness lt).elim
  · exact (cv.minimal w cw.row cw.restriction cw.witness gt).elim

/-- 最短截点不高于同一原树中的任一见证截点。 -/
theoremₛ Js_least_witness_cut_d.height_le_l
    {ω a s W κ : M.Domain} {u v : Fin 11 → M.Domain}
    (cv : Js_least_witness_cut_d Z ω a s W κ u v)
    {w : Fin 11 → M.Domain}
    (row : Js_cover_tree_row_d Z ω a s w)
    (cut : Js_cover_tree_restriction_d w u)
    (witness : Js_least_witness_terminal_d Z ω W κ w) :
    M.MemberSubset (v 0) (w 0) := by
  have ov := cv.row.tree.order.ordinal
  have ow := row.tree.order.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov ow with eq | lt | gt
  · intro i hi
    exact eq ▸ hi
  · exact ow.transitive (v 0) lt
  · exact (cv.minimal w row cut witness gt).elim

/-- 独立最短截点在同一原树中互相给出逐列限制。 -/
theoremₛ Js_least_witness_cut_d.aligns_l
    {ω a s W κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (cv : Js_least_witness_cut_d Z ω a s W κ u v)
    (cw : Js_least_witness_cut_d Z ω a s W κ u w) :
    Js_cover_tree_restriction_d v w := by
  apply Js_cover_tree_restriction_d.of_ordered_cuts_l cv.restriction cw.restriction
  intro i hi
  exact Js_least_witness_cut_d.height_eq_l Z cv cw ▸ hi

/-- 反向的独立最短截点限制由同一高度等式得到。 -/
theoremₛ Js_least_witness_cut_d.aligns_symm_l
    {ω a s W κ : M.Domain} {u v w : Fin 11 → M.Domain}
    (cv : Js_least_witness_cut_d Z ω a s W κ u v)
    (cw : Js_least_witness_cut_d Z ω a s W κ u w) :
    Js_cover_tree_restriction_d w v := by
  apply Js_cover_tree_restriction_d.of_ordered_cuts_l cw.restriction cv.restriction
  intro i hi
  rw [Js_least_witness_cut_d.height_eq_l Z cv cw]
  exact hi

/-- Claim 5.4 第一段的同树分支：较低阈值的最短截点是任一较高阈值
    见证的原树前缀。较高阈值的一致经阈值包含限制到较低阈值。 -/
theoremₛ js_least_witness_lower_prefix_of_higher_witness_l
    {ω a s W κ upperBound : M.Domain} {u v w : Fin 11 → M.Domain}
    (lower : Js_least_witness_cut_d Z ω a s W κ u v)
    (higherRow : Js_cover_tree_row_d Z ω a s w)
    (higherCut : Js_cover_tree_restriction_d w u)
    (bound : M.MemberSubset κ upperBound)
    (higherWitness : Js_least_witness_terminal_d Z ω W upperBound w) :
    Js_cover_tree_restriction_d v w := by
  have lowerWitness : Js_least_witness_terminal_d Z ω W κ w := by
    obtain ⟨i, d, Y, V, last, row, model, agreement⟩ := higherWitness
    exact ⟨i, d, Y, V, last, row, model, fun x hx => agreement x (bound x hx)⟩
  exact Js_cover_tree_restriction_d.of_ordered_cuts_l lower.restriction higherCut
    (Js_least_witness_cut_d.height_le_l Z lower higherRow higherCut lowerWitness)

/-- 同一原树的内部记录族，以各自的阈值索引对应的最小见证截点。 -/
structure Js_least_witness_cut_family_d
    (Z : M.Models ZF) (ω a s F W : M.Domain)
    (u : Fin 11 → M.Domain) : Prop where
  ordinal : M.IsOrdinal s
  root : M.mem a s
  ambient : Js_cover_tree_row_d Z ω a s u
  rows : ∀ n r, Rd_entry_d n r F → ∃ v : Fin 11 → M.Domain,
    Rt_tuple_d v r ∧ Js_least_witness_cut_d Z ω a s W n u v
  covers : ∀ i, M.mem i s → ∃ n r, ∃ v : Fin 11 → M.Domain,
    Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.mem i (v 0)

/-- 按内部记录码读取唯一的最短截点。 -/
theoremₛ Js_least_witness_cut_family_d.row_cut_l
    {ω a s F W n r : M.Domain} {u : Fin 11 → M.Domain}
    {v : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u)
    (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) :
    Js_least_witness_cut_d Z ω a s W n u v := by
  obtain ⟨w, record, cut⟩ := source.rows n r nr
  have eq : w = v := rt_tuple_inj_l record code
  subst w
  exact cut

/-- 同树最小截点族实际产生既有 `Js_cover_prefix_family_d`。其 `aligns`
    由两次原表限制读回证明，`covers` 原样保留为并长的共尾覆盖。 -/
theoremₛ Js_least_witness_cut_family_d.to_cover_prefix_family_l
    {ω a s F W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u) :
    Js_cover_prefix_family_d Z ω a s F := by
  refine ⟨source.ordinal, source.root, ?_, source.covers, ?_⟩
  · intro n r nr
    obtain ⟨v, code, cut⟩ := source.rows n r nr
    exact ⟨v, code, cut.row⟩
  · intro n r m t v w nr mt cv cw sub
    exact Js_cover_tree_restriction_d.of_ordered_cuts_l
      (source.row_cut_l Z nr cv).restriction
      (source.row_cut_l Z mt cw).restriction sub

/-- 从共尾的最短见证末模型取得实际极限入腿。低段一致由末段见证的
    阈值下传，模型行沿两个精确前缀进入已加极限节点的原图。 -/
theoremₛ Js_least_witness_cut_family_d.limit_legs_l
    {ω a s F W δ T Q G E A K N L D d Y V Ξ : M.Domain}
    {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u)
    (extension : Js_phalanx_restriction_d (u 0) T Q G E A K N L D
      (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9))
    (cofinal : ∀ ξ, M.mem ξ Ξ → ∃ n r, Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (tail : ∀ ξ, M.mem ξ Ξ → ∀ {n r : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → ∀ {i model X S : M.Domain},
      M.SuccessorOf (v 0) i → Rd_entry_d i model (v 2) → Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X S →
      ∃ incoming, It_map_d G i δ incoming ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω model d X Y incoming ∧
        (∀ x, M.mem x ξ → M.mem x X) ∧
        (∀ x, M.mem x ξ → Rd_entry_d x x incoming)) :
    ∀ ξ, M.mem ξ Ξ → ∃ i model X S incoming,
      Js_least_witness_limit_leg_d Z ω δ T Q G d Y V W ξ i model X S incoming := by
  intro ξ hξ
  obtain ⟨n, r, nr, ξn⟩ := cofinal ξ hξ
  obtain ⟨v, code, cut⟩ := source.rows n r nr
  obtain ⟨i, model, X, S, last, row, lower, agrees⟩ := cut.witness
  have ambientRow := (cut.restriction.tables.model i model).mp row
  have upperRow := ((extension.model i model).mp ambientRow.2).2
  obtain ⟨incoming, edge, map, closed, fixed⟩ := tail ξ hξ nr code last row lower
  exact ⟨i, model, X, S, incoming, upperRow, lower, edge, map, closed,
    fun x hx => agrees x (ξn x hx), fixed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
