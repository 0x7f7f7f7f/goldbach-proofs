import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitCanonicalQuotient
import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.PhalanxExchangeTailFixed

/-! # Claim 5.4 的被动极限层

把同树最短截点的阈值坐标与原树阶段坐标分开读取。先用一个真实尾段阶段
同时压过阈值和首个交换点，再由原交换界证明实际极限入腿固定该阈值以下。
规范商投影逐条认证这些入腿。前缀族的长度是真正并树的极限长度，
其自身没有顶节点。加顶的树保留原记录，并提供原见证终点到新极限的树序。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在最短截点族中，把一个给定阶段同时放在阈值之上与终端阶段之上。
    若新取记录的阈值偏低，同树最短性迫使它的树长包含旧树长，从而与
    该阶段不在旧终端中矛盾。 -/
theoremₛ Js_least_witness_cut_family_d.record_above_l
    {ω a s F W κ : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a s F W u)
    (oκ : M.IsOrdinal κ)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    {b ξ : M.Domain} (hb : M.mem b s) (hξ : M.mem ξ κ) :
    ∃ n r, ∃ v : Fin 11 → M.Domain, ∃ i model X S, Rd_entry_d n r F ∧ Rt_tuple_d v r ∧
      M.MemberSubset ξ n ∧ M.SuccessorOf (v 0) i ∧
      (b = i ∨ M.mem b i) ∧ Rd_entry_d i model (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X S ∧
      Js_least_witness_agrees_d W X n := by
  have oξ : M.IsOrdinal ξ := oκ.mem hξ
  have extend (n r : M.Domain) (nr : Rd_entry_d n r F)
      (v : Fin 11 → M.Domain) (code : Rt_tuple_d v r)
      (cut : Js_least_witness_cut_d Z ω a s W n u v)
      (ξn : M.MemberSubset ξ n) :
      ∃ m t, ∃ w : Fin 11 → M.Domain, ∃ j model X S, Rd_entry_d m t F ∧ Rt_tuple_d w t ∧
        M.MemberSubset ξ m ∧ M.SuccessorOf (w 0) j ∧
        (b = j ∨ M.mem b j) ∧ Rd_entry_d j model (w 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) model X S ∧
        Js_least_witness_agrees_d W X m := by
    obtain ⟨i, model, X, S, last, row, lower, agreement⟩ := cut.witness
    by_cases bi : b = i ∨ M.mem b i
    · exact ⟨n, r, v, i, model, X, S, nr, code, ξn, last, bi, row, lower, agreement⟩
    · obtain ⟨m, t, w, mt, codeW, bw⟩ := source.covers b hb
      have cutW := source.row_cut_l Z mt codeW
      obtain ⟨j, modelW, XW, SW, lastW, rowW, lowerW, agreementW⟩ := cutW.witness
      have bj : b = j ∨ M.mem b j := by
        rcases (lastW b).mp bw with hbj | same
        · exact Or.inr hbj
        · exact Or.inl (Z.1.eq_of_same_members b j same)
      have ξm : M.MemberSubset ξ m := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oξ (thresholdOrdinal m t mt) with eq | lt | gt
        · intro x hx
          exact eq ▸ hx
        · exact (thresholdOrdinal m t mt).transitive ξ lt
        · have hmn : M.mem m n := ξn m gt
          have submn : M.MemberSubset m n := (thresholdOrdinal n r nr).transitive m hmn
          have lowerPrefix := js_least_witness_lower_prefix_of_higher_witness_l Z cutW
            cut.row cut.restriction submn cut.witness
          have heightSub : M.MemberSubset (w 0) (v 0) := by
            intro x hx
            exact (cut.row.tree.order.bound x x ((lowerPrefix.tables.order x x).mp
              (cutW.row.tree.order.refl x hx)).1).2
          have bv : M.mem b (v 0) := heightSub b bw
          have bi' : b = i ∨ M.mem b i := by
            rcases (last b).mp bv with hbi | same
            · exact Or.inr hbi
            · exact Or.inl (Z.1.eq_of_same_members b i same)
          exact (bi bi').elim
      exact ⟨m, t, w, j, modelW, XW, SW, mt, codeW, ξm, lastW, bj, rowW, lowerW, agreementW⟩
  obtain ⟨n, r, nr, ξn⟩ := cofinal ξ hξ
  obtain ⟨v, code, cut⟩ := source.rows n r nr
  exact extend n r nr v code cut ξn

/-- 给并树加上极限节点后，从原记录生成余尾固定入腿。
    每条入腿的固定性来自实际交换界，投影来自同一规范直极限商。 -/
theoremₛ js_least_witness_passive_limit_agreement_l
    {ω a δ s F W κ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_least_witness_cut_family_d Z ω a δ F W u)
    (ambient : Js_cover_tree_row_d Z ω a s U)
    (extension : Js_cover_tree_restriction_d u U)
    {d Y S h cut Δ : M.Domain}
    (hδs : M.mem δ (U 0)) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (κLimit : M.IsLimitOrdinal κ) (κW : M.mem κ W) (transW : M.TransitiveSet W)
    (κcut : M.MemberSubset κ cut)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (terminalEdge : ∀ {n r} {v : Fin 11 → M.Domain} {i}, Rd_entry_d n r F → Rt_tuple_d v r →
      M.SuccessorOf (v 0) i → Rd_entry_d i δ (U 1))
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (U 1) ∧ M.mem i (U 9))
    (steps : ∀ i stage, M.mem stage (U 0) → M.mem a stage →
      M.SuccessorOf stage i → It_step_d Z ω (U 1) (U 2) (U 3) (U 4) i stage)
    (limits : ∀ stage, M.mem stage (U 0) → M.mem a stage →
      M.IsLimitOrdinal stage → It_limit_d (U 1) (U 2) (U 3) stage)
    (sources : ∀ i code, Rd_entry_d i code (U 2) → It_source_d Z ω code)
    (first : Js_first_exchange_d (U 1) (U 4) (U 7))
    (exchange : Rd_entry_d h cut (U 7)) (hδ : M.mem h δ) (oCut : M.IsOrdinal cut)
    (row : Rd_entry_d δ d (U 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (transY : M.TransitiveSet Y) :
    Js_least_witness_agrees_d W Y κ ∧
      ∃ Qdom r, Fn0_d Qdom Y r ∧ ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
        Js_least_witness_limit_leg_d Z ω δ (U 1) (U 2) (U 3) d Y S W ξ
          i model X R incoming ∧ It_project_d r i incoming := by
  have tree := ambient.tree
  have maps := ambient.maps
  have noDrop : ¬ M.mem δ (U 9) := by
    intro hd
    obtain ⟨j, last⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem last.predecessor_mem) last limit
  obtain_dep ⟨Tail, _, readTail, _, _, cofinalTail, availableTail⟩ :=
    js_phalanx_limit_tail_l Z tree maps hδs haδ limit finite readDrop noDrop
  obtain_dep ⟨B, _, Qdom, _, _, _, r, _, _, _, _, readB, _, _, _, _, value, _, _, projects, _, _⟩ :=
    js_phalanx_canonical_limit_from_maps_l Z tree maps hδs haδ limit dropSteps finite
      readDrop ambient.literal row target transY
  have legs : ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
      Js_least_witness_limit_leg_d Z ω δ (U 1) (U 2) (U 3) d Y S W ξ
        i model X R incoming ∧ It_project_d r i incoming := by
    intro ξ hξ
    obtain_dep ⟨k, hkTail, hk⟩ := cofinalTail h hδ
    obtain ⟨hkδ, _, ak, dropK⟩ := (readTail k).mp hkTail
    obtain_dep ⟨n, r₀, v, i, model, X, R, nr, code, ξn, last, ki, rowV, lower, agreement⟩ :=
      source.record_above_l Z κLimit.1 cofinal thresholdOrdinal hkδ hξ
    have original := source.row_cut_l Z nr code
    have iδ : M.mem i δ := original.row.bounded i last.predecessor_mem
    have oi := limit.1.mem iδ
    have pastK : M.MemberSubset k i := by
      rcases ki with eq | hki
      · intro x hx
        exact eq ▸ hx
      · exact oi.transitive k hki
    have hi : M.mem h i := pastK h hk
    have ai : M.mem a i := pastK a ak
    have iEdge := terminalEdge nr code last
    have hiTail : M.mem i Tail := (readTail i).mpr
      ⟨iδ, iEdge, ai, fun x dx => pastK x (dropK x dx)⟩
    have hiB : M.mem i B := (readB i).mpr ((readTail i).mp hiTail)
    obtain_dep ⟨incoming, hIncoming⟩ := availableTail i δ hiTail iEdge (tree.order.refl δ hδs)
    have rowU := ((extension.tables.model i model).mp
      ((original.restriction.tables.model i model).mp rowV).2).2
    obtain_dep ⟨X', R', modelMem, _⟩ := ambient.literal i model rowU
    obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) modelMem.1 lower
    subst X' R'
    have incomingMap := maps.typed i δ incoming model X R d Y S hIncoming rowU row modelMem.1 target.1
    have ξW : M.mem ξ W := transW κ κW ξ hξ
    have agreementξ : ∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X) :=
      fun x hx => agreement x (ξn x hx)
    have closed : M.MemberSubset ξ X := fun x hx => (agreementξ x hx).mp (transW ξ ξW x hx)
    have ξcut : M.MemberSubset ξ cut := fun x hx => κcut x (κLimit.1.transitive ξ hξ x hx)
    have fixed := js_phalanx_exchange_tail_fixed_l Z tree maps steps limits sources ambient.literal
      first exchange hi (Or.inr ai) oCut (κLimit.1.mem hξ) ξcut rowU modelMem closed δ incoming hIncoming
    exact ⟨i, model, X, R, incoming, ⟨rowU, lower, hIncoming, incomingMap, closed, agreementξ, fixed⟩,
      projects i incoming hiB hIncoming⟩
  have agreement : Js_least_witness_agrees_d W Y κ :=
    js_least_witness_limit_agreement_l Z (Ξ := κ) κLimit.2.2 (by
      intro ξ hξ
      obtain ⟨i, model, X, R, incoming, leg, _⟩ := legs ξ hξ
      exact ⟨i, model, X, R, incoming, leg⟩)
  exact ⟨agreement, Qdom, r, value, legs⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
