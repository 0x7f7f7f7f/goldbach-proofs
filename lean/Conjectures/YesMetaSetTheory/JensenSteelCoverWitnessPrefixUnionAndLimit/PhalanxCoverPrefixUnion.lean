import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion

/-! # Jensen–Steel 5.4 的原前缀并

以同一内部记录列存放相容的原树及其各阶段谓词。在记录列的传递闭包中
逐列分离，构造实际并表。每个旧前缀都从所得集合按原图的指标完整回读。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原记录的坐标依次为长度、树序、模型、嵌入、操作、施加初段、度数、
    两个交换点表、下降集和各阶段的谓词。 -/
structure Js_cover_tree_row_d (ω a s : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  bounded : M.MemberSubset (v 0) s
  tree : Js_phalanx_tables_d Z a (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  maps : Js_phalanx_actual_maps_d Z ω a (v 1) (v 2) (v 3) (v 9)
  map_keys : ∀ r f, Rd_entry_d r f (v 3) → ∃ i j, KPair_d M r i j
  literal : ∀ i c, Rd_entry_d i c (v 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c
  predicates : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) (v 10) (v 0)

/-- 旧树是新树的原表限制，谓词表也在相同指标上限制。 -/
structure Js_cover_tree_restriction_d (v w : Fin 11 → M.Domain) : Prop where
  tables : Js_phalanx_restriction_d (v 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
    (w 9) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  predicates : ∀ i A, Rd_entry_d i A (v 10) ↔ M.mem i (v 0) ∧ Rd_entry_d i A (w 10)

/-- 已相容的最短见证树组成一个内部记录族，长度共尾于指定并长。 -/
structure Js_cover_prefix_family_d (ω a s F : M.Domain) : Prop where
  ordinal : M.IsOrdinal s
  root : M.mem a s
  rows : ∀ n r, Rd_entry_d n r F → ∃ v : Fin 11 → M.Domain,
    Rt_tuple_d v r ∧ Js_cover_tree_row_d Z ω a s v
  covers : ∀ i, M.mem i s → ∃ n r, ∃ v : Fin 11 → M.Domain,
    Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.mem i (v 0)
  aligns : ∀ {n r m t} {v w : Fin 11 → M.Domain},
    Rd_entry_d n r F → Rd_entry_d m t F → Rt_tuple_d v r → Rt_tuple_d w t →
    M.MemberSubset (v 0) (w 0) → Js_cover_tree_restriction_d v w

theoremₛ Js_cover_prefix_family_d.row_l {ω a s F n r : M.Domain} {v : Fin 11 → M.Domain}
    (family : Js_cover_prefix_family_d Z ω a s F) (hn : Rd_entry_d n r F)
    (code : Rt_tuple_d v r) : Js_cover_tree_row_d Z ω a s v := by
  obtain_dep ⟨w, record, row⟩ := family.rows n r hn
  exact rt_tuple_inj_l record code ▸ row

/-- 从同一内部记录列构造的逐列并。第一列为树长，其他列保持原指标。 -/
structure Js_cover_prefix_union_d (F s : M.Domain) (U : Fin 11 → M.Domain) : Prop where
  length : U 0 = s
  member : ∀ h x, M.mem x (U h) ↔ Tg_run_value_d h F x
  restriction : ∀ {n r} {v : Fin 11 → M.Domain}, Rd_entry_d n r F → Rt_tuple_d v r →
    Js_cover_tree_restriction_d v U

private theoremₛ js_cover_union_entries_l {F x y : M.Domain} {U : Fin 11 → M.Domain}
    (member : ∀ h x, M.mem x (U h) ↔ Tg_run_value_d h F x) (h : Fin 11) :
    Rd_entry_d x y (U h) ↔ ∃ n r, ∃ v : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ Rd_entry_d x y (v h) := by
  refine ⟨fun ⟨p, pair, hp⟩ => ?_, fun ⟨n, r, v, nr, code, p, pair, hp⟩ => ?_⟩
  · obtain_dep ⟨v, n, r, nr, code, hp⟩ := (member h p).mp hp
    exact ⟨n, r, v, nr, code, p, pair, hp⟩
  · exact ⟨p, pair, (member h p).mpr ⟨v, n, r, nr, code, hp⟩⟩

theoremₛ Js_cover_prefix_union_d.entries_l {F s x y : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) (h : Fin 11) :
    Rd_entry_d x y (U h) ↔ ∃ n r, ∃ v : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ Rd_entry_d x y (v h) :=
  js_cover_union_entries_l un.member h

private theoremₛ js_cover_union_maps_l {F i j f : M.Domain} {U : Fin 11 → M.Domain}
    (member : ∀ h x, M.mem x (U h) ↔ Tg_run_value_d h F x) :
    It_map_d (U 3) i j f ↔ ∃ n r, ∃ v : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ It_map_d (v 3) i j f := by
  refine ⟨fun ⟨key, pair, row⟩ => ?_, fun ⟨n, r, v, nr, code, key, pair, row⟩ => ?_⟩
  · obtain_dep ⟨n, r, v, nr, code, old⟩ := (js_cover_union_entries_l member 3).mp row
    exact ⟨n, r, v, nr, code, key, pair, old⟩
  · exact ⟨key, pair, (js_cover_union_entries_l member 3).mpr ⟨n, r, v, nr, code, row⟩⟩

theoremₛ Js_cover_prefix_union_d.maps_l {F s i j f : M.Domain} {U : Fin 11 → M.Domain}
    (un : Js_cover_prefix_union_d F s U) :
    It_map_d (U 3) i j f ↔ ∃ n r, ∃ v : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ It_map_d (v 3) i j f :=
  js_cover_union_maps_l un.member

theoremₛ Js_cover_prefix_family_d.length_compare_l {ω a s F n r m t : M.Domain}
    {v w : Fin 11 → M.Domain} (family : Js_cover_prefix_family_d Z ω a s F)
    (nr : Rd_entry_d n r F) (mt : Rd_entry_d m t F) (cv : Rt_tuple_d v r) (cw : Rt_tuple_d w t) :
    M.MemberSubset (v 0) (w 0) ∨ M.MemberSubset (w 0) (v 0) := by
  have vo := (family.row_l Z nr cv).tree.order.ordinal
  have wo := (family.row_l Z mt cw).tree.order.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) vo wo with eq | lt | gt
  · exact Or.inl (fun i hi => eq ▸ hi)
  · exact Or.inl (wo.transitive (v 0) lt)
  · exact Or.inr (vo.transitive (w 0) gt)

/-- 逐列取并并证明原指标的精确回读。对任一枚举到的较晚记录，只在旧
    阶段的范围取回原行。较早记录则通过其原初段见证直接进入该行。 -/
theoremₛ Js_cover_prefix_family_d.union_l {ω a s F : M.Domain}
    (family : Js_cover_prefix_family_d Z ω a s F) :
    ∃ U : Fin 11 → M.Domain, Js_cover_prefix_union_d F s U := by
  obtain_dep ⟨B, trans, fB, _⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z F
  have collect (h : Fin 11) : ∃ W, ∀ p, M.mem p W ↔ Tg_run_value_d h F p := by
    obtainₛ W, spec := ⟪p ∈ B | Tg_run_value_d[10, h] (F, p)⟫
    refine ⟨W, fun p => (spec p).trans ⟨And.right, fun hp => ⟨?_, hp⟩⟩⟩
    obtain_dep ⟨v, n, r, ⟨key, tag, row⟩, code, hp⟩ := hp
    have rB := (tag.mem_l M trans (trans F fB key row)).2
    have tuple : Rt_tuple_d (n := 10) v r := code
    exact trans (v h) (Rt_tuple_d.members_l tuple trans rB h) p hp
  let U (h : Fin 11) := Classical.choose (collect h)
  have member (h : Fin 11) (x : M.Domain) :
      M.mem x (U h) ↔ Tg_run_value_d h F x := Classical.choose_spec (collect h) x
  have localize (scope : M.Domain → Prop) (value : (Fin 11 → M.Domain) → Prop)
      (unionRead : value U ↔ ∃ n r, ∃ w : Fin 11 → M.Domain,
        Rd_entry_d n r F ∧ Rt_tuple_d w r ∧ value w)
      (scopeRead : ∀ {w : Fin 11 → M.Domain}, Js_cover_tree_row_d Z ω a s w →
        value w → scope (w 0))
      (restrictRead : ∀ {v w : Fin 11 → M.Domain}, Js_cover_tree_restriction_d v w →
        (value v ↔ scope (v 0) ∧ value w))
      {n r : M.Domain} {v : Fin 11 → M.Domain} (nr : Rd_entry_d n r F) (cv : Rt_tuple_d v r) :
      value v ↔ scope (v 0) ∧ value U := by
    refine ⟨fun hv => ⟨scopeRead (family.row_l Z nr cv) hv, unionRead.mpr ⟨n, r, v, nr, cv, hv⟩⟩, ?_⟩
    rintro ⟨bound, hu⟩
    obtain_dep ⟨m, t, w, mt, cw, hw⟩ := unionRead.mp hu
    rcases family.length_compare_l Z nr mt cv cw with smaller | larger
    · exact (restrictRead (family.aligns nr mt cv cw smaller)).mpr ⟨bound, hw⟩
    · exact ((restrictRead (family.aligns mt nr cw cv larger)).mp hw).2
  have length : U 0 = s := by
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro hi
      obtain_dep ⟨v, n, r, nr, code, old⟩ := (member 0 i).mp hi
      exact (family.row_l Z nr code).bounded i old
    · intro hi
      obtain_dep ⟨n, r, v, nr, code, old⟩ := family.covers i hi
      exact (member 0 i).mpr ⟨v, n, r, nr, code, old⟩
  have entries (h : Fin 11) (x y : M.Domain) :=
    js_cover_union_entries_l (x := x) (y := y) member h
  have maps (i j f : M.Domain) := js_cover_union_maps_l (i := i) (j := j) (f := f) member
  have drop (i : M.Domain) : M.mem i (U 9) ↔ ∃ n r, ∃ v : Fin 11 → M.Domain,
      Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.mem i (v 9) := by
    exact (member 9 i).trans ⟨fun ⟨v, n, r, nr, code, hi⟩ => ⟨n, r, v, nr, code, hi⟩,
      fun ⟨n, r, v, nr, code, hi⟩ => ⟨v, n, r, nr, code, hi⟩⟩
  refine ⟨U, length, member, ?_⟩
  intro n r v nr code
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact (localize (M.mem j ·) (fun w => Rd_entry_d i j (w 1)) (entries 1 i j)
      (fun w ij => (w.tree.order.bound i j ij).2)
      (fun cut => (cut.tables.order i j).trans and_comm) nr code).trans and_comm
  · intro i c
    exact localize (M.mem i ·) (fun w => Rd_entry_d i c (w 2)) (entries 2 i c)
      (fun w ic => (w.tree.model_domain i).mpr ⟨c, ic⟩) (fun cut => cut.tables.model i c) nr code
  · intro i j f
    exact localize (M.mem j ·) (fun w => It_map_d (w 3) i j f) (maps i j f)
      (fun w edge => (w.tree.order.bound i j (w.tree.map_order i j f edge)).2)
      (fun cut => cut.tables.map i j f) nr code
  · intro i p
    exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
      (fun w => Rd_entry_d i p (w 4)) (entries 4 i p)
      (fun w ip => ((w.tree.move_domain i).mp ⟨p, ip⟩).2) (fun cut => cut.tables.move i p) nr code
  · intro j c
    exact localize (M.mem j ·) (fun w => Rd_entry_d j c (w 5)) (entries 5 j c)
      (fun w jc => (w.tree.applied_bound j c jc).1) (fun cut => cut.tables.applied j c) nr code
  · intro j k
    exact localize (M.mem j ·) (fun w => Rd_entry_d j k (w 6)) (entries 6 j k)
      (fun w jk => (w.tree.degree_domain j).mpr ⟨k, jk⟩) (fun cut => cut.tables.degree j k) nr code
  · intro i ν
    exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
      (fun w => Rd_entry_d i ν (w 7)) (entries 7 i ν)
      (fun w iv => (w.tree.nu_domain i).mp ⟨ν, iv⟩) (fun cut => cut.tables.nu i ν) nr code
  · intro i lam
    exact localize (fun α => ∃ j, M.mem j α ∧ M.SuccessorOf j i)
      (fun w => Rd_entry_d i lam (w 8)) (entries 8 i lam)
      (fun w il => (w.tree.lambda_domain i).mp ⟨lam, il⟩) (fun cut => cut.tables.lambda i lam) nr code
  · intro i
    exact (localize (M.mem i ·) (fun w => M.mem i (w 9)) (drop i)
      (fun w hi => (w.tree.drop_bound i hi).1)
      (fun cut => (cut.tables.drop i).trans and_comm) nr code).trans and_comm
  · intro i A
    exact localize (M.mem i ·) (fun w => Rd_entry_d i A (w 10)) (entries 10 i A)
      (fun w iA => (w.predicates.2.2 i).mpr ⟨A, iA⟩) (fun cut => cut.predicates i A) nr code

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
