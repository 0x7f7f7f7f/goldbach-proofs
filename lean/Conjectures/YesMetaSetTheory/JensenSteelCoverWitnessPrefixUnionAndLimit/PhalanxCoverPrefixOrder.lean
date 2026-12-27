import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion

/-! # 原树序与函数图在并上的认证

同一终点的所有前驱在任一包含终点的前缀中精确读取。函数性在包含
两行的较长前缀中验证，适用于稀疏的映射图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ Js_cover_prefix_union_d.order_bound_l {ω a s F i j : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F)
    (ij : Rd_entry_d i j (U 1)) : M.mem i s ∧ M.mem j s := by
  obtain_dep ⟨n, r, v, nr, code, edge⟩ := (un.entries_l 1).mp ij
  have row := family.row_l Z nr code
  obtain ⟨hi, hj⟩ := row.tree.order.bound i j edge
  exact ⟨row.bounded i hi, row.bounded j hj⟩

theoremₛ Js_cover_prefix_union_d.order_l {ω a s F : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F) :
    It_order_d s (U 1) := by
  have old {n r j : M.Domain} {v : Fin 11 → M.Domain} (nr : Rd_entry_d n r F)
      (code : Rt_tuple_d v r) (hj : M.mem j (v 0)) (i : M.Domain) :
      Rd_entry_d i j (U 1) ↔ Rd_entry_d i j (v 1) := by
    have read := (un.restriction nr code).tables.order i j
    exact ⟨fun ij => read.mpr ⟨ij, hj⟩, fun ij => (read.mp ij).1⟩
  refine ⟨family.ordinal, ?_, (fun _ _ ij => un.order_bound_l Z family ij),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨v, n, r, nr, code, old⟩ := (un.member 1 p).mp hp
    exact (family.row_l Z nr code).tree.order.relation p old
  · intro i hi
    obtain_dep ⟨n, r, v, nr, code, iv⟩ := family.covers i hi
    exact (old nr code iv i).mpr ((family.row_l Z nr code).tree.order.refl i iv)
  · intro i j k ij jk
    obtain_dep ⟨n, r, v, nr, code, kv⟩ := family.covers k (un.order_bound_l Z family jk).2
    have o := (family.row_l Z nr code).tree.order
    have jkv := (old nr code kv j).mp jk
    have ijv := (old nr code (o.bound j k jkv).1 i).mp ij
    exact (old nr code kv i).mpr (o.trans i j k ijv jkv)
  · intro i j ij
    obtain_dep ⟨n, r, v, nr, code, edge⟩ := (un.entries_l 1).mp ij
    exact (family.row_l Z nr code).tree.order.forward i j edge
  · intro i j k ik jk
    obtain_dep ⟨n, r, v, nr, code, kv⟩ := family.covers k (un.order_bound_l Z family jk).2
    have o := (family.row_l Z nr code).tree.order
    have ikv := (old nr code kv i).mp ik
    have jkv := (old nr code kv j).mp jk
    exact (o.chain i j k ikv jkv).imp
      (old nr code (o.bound j k jkv).1 i).mpr (old nr code (o.bound i k ikv).1 j).mpr
  · intro i j hj succ
    obtain_dep ⟨n, r, v, nr, code, jv⟩ := family.covers j hj
    have o := (family.row_l Z nr code).tree.order
    obtain_dep ⟨k, kj, read⟩ := o.predecessor i j jv succ
    have kv := o.ordinal.transitive j jv k kj
    exact ⟨k, kj, fun x => (old nr code jv x).trans
      ((read x).trans (or_congr Iff.rfl (old nr code kv x).symm))⟩
  · intro δ hδ lim i iδ
    obtain_dep ⟨n, r, v, nr, code, δv⟩ := family.covers δ hδ
    obtain_dep ⟨j, jδ, jδv, above⟩ := (family.row_l Z nr code).tree.order.cofinal δ δv lim i iδ
    exact ⟨j, jδ, (old nr code δv j).mpr jδv, above⟩

/-- 若原列是函数，且旧图的每行都进入较长前缀，所得并仍为函数。
    两行的唯一性在同一个原见证树中验证。 -/
theoremₛ Js_cover_prefix_union_d.function_l {ω a s F : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F)
    (h : Fin 11)
    (function : ∀ {v : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s v → M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (v h))
    (retain : ∀ {v w : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s v →
      Js_cover_tree_restriction_d v w → ∀ x y, Rd_entry_d x y (v h) → Rd_entry_d x y (w h)) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (U h) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain_dep ⟨v, n, r, nr, code, old⟩ := (un.member h p).mp hp
    exact (function (family.row_l Z nr code)).1 p old
  · intro x y z xy xz
    obtain_dep ⟨n, r, v, nr, cv, xyv⟩ := (un.entries_l h).mp xy
    obtain_dep ⟨m, t, w, mt, cw, xzw⟩ := (un.entries_l h).mp xz
    have lv := family.row_l Z nr cv
    have lw := family.row_l Z mt cw
    rcases family.length_compare_l Z nr mt cv cw with vw | wv
    · exact (function lw).2 x y z (retain lv (family.aligns nr mt cv cw vw) x y xyv) xzw
    · exact (function lv).2 x y z xyv (retain lw (family.aligns mt nr cw cv wv) x z xzw)

theoremₛ Js_cover_prefix_union_d.map_order_l {ω a s F i j f : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F)
    (edge : It_map_d (U 3) i j f) : Rd_entry_d i j (U 1) := by
  obtain_dep ⟨n, r, v, nr, code, old⟩ := un.maps_l.mp edge
  exact (un.entries_l 1).mpr ⟨n, r, v, nr, code, (family.row_l Z nr code).tree.map_order i j f old⟩

/-- 稀疏原映射列的函数性使用真实有序对键。 -/
theoremₛ Js_cover_prefix_union_d.map_function_l {ω a s F : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (family : Js_cover_prefix_family_d Z ω a s F) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (U 3) := by
  refine un.function_l Z family 3 (fun row => row.tree.maps) ?_
  intro v w row cut r f rf
  obtain_dep ⟨i, j, pair⟩ := row.map_keys r f rf
  obtain_dep ⟨r', tag, old⟩ := ((cut.tables.map i j f).mp ⟨r, pair, rf⟩).2
  exact kpair_unique_l M Z.1 tag pair ▸ old

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
