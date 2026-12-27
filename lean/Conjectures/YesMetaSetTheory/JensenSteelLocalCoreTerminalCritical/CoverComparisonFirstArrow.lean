import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 多根原比较枝的首个非根后继

Jensen–Steel 5.6。在原终点枝上取严格高于末根的最小节点。极限处的
原前驱共尾性迫使它为后继，原映射沿根段的稀疏性确定其施加前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 首个非根后继的原操作与实际映射。最小性在原序数和原树序上读出。 -/
structure Js_cover_branch_start_d (a β T G E r t s i p e g : M.Domain) : Prop where
  node : M.mem s β
  after_roots : M.mem a s
  successor : M.SuccessorOf s i
  predecessor : It_pred_d T r s
  on_branch : Rd_entry_d s t T
  least : ∀ q, M.mem a q → Rd_entry_d q t T → s = q ∨ M.mem s q
  operation : Rd_entry_d i p E
  first_map : It_map_d G r s e
  tail_map : It_map_d G s t g

/-- 由任意原根的终点映射定位原首箭头及同枝的原尾图，包括末根本身。 -/
theoremₛ js_cover_first_branch_arrow_l
    {ω a β T Q G E A K N L D r t h : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (root : M.mem r a ∨ r = a) (afterRoots : M.mem a t) (terminal : It_map_d G r t h) :
    ∃ s i p e g, Js_cover_branch_start_d a β T G E r t s i p e g := by
  have rt := tree.map_order r t h terminal
  have ht := (tree.order.bound r t rt).2
  obtainₛ B, read := ⟪x ∈ β | a ∈ x ∧ Rd_entry_d(x, t, T)⟫
  have tB := (read t).mpr ⟨ht, afterRoots, tree.order.refl t ht⟩
  obtain_dep ⟨s, sB, least⟩ := tree.order.ordinal.wellOrder.least B
    (fun q hq => ((read q).mp hq).1) ⟨t, tB⟩
  obtain ⟨hs, as, st⟩ := (read s).mp sB
  have os := tree.order.ordinal.mem hs
  have minimum q (aq : M.mem a q) (qt : Rd_entry_d q t T) : s = q ∨ M.mem s q :=
    (least q ((read q).mpr ⟨(tree.order.bound q t qt).1, aq, qt⟩)).imp
      (Z.1.eq_of_same_members s q) id
  have excludeEarlier {q : M.Domain} (qs : M.mem q s) (aq : M.mem a q)
      (qt : Rd_entry_d q t T) : False := by
    rcases minimum q aq qt with eq | sq
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (eq.symm ▸ qs)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive q qs s sq)
  have hasSuccessor : ∃ i, M.SuccessorOf s i := by
    rcases os.classify Z.1 with empty | ⟨i, _, next⟩ | limit
    · exact (empty a as).elim
    · exact ⟨i, next⟩
    · obtain_dep ⟨q, qs, aq⟩ := limit.2.2 a as
      obtain_dep ⟨v, vs, vsTree, qv⟩ := tree.order.cofinal s hs limit q qs
      have av := qv.elim (fun eq => eq ▸ aq) (fun lt => (os.mem vs).transitive q lt a aq)
      exact (excludeEarlier vs av (tree.order.trans v s t vsTree st)).elim
  obtain_dep ⟨i, next⟩ := hasSuccessor
  obtain_dep ⟨k, pred⟩ := tree.order.predecessor i s hs next
  have hk := tree.order.ordinal.transitive s hs k pred.1
  have ks : Rd_entry_d k s T := (pred.2 k).mpr (Or.inr (tree.order.refl k hk))
  have kt := tree.order.trans k s t ks st
  have kRoot : M.mem k a ∨ k = a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (os.mem pred.1) (os.mem as) with eq | ka | ak
    · exact Or.inr eq
    · exact Or.inl ka
    · exact (excludeEarlier pred.1 ak kt).elim
  have rLower := root.elim (os.transitive a as r) (fun eq => eq.symm ▸ as)
  have rs : Rd_entry_d r s T := by
    rcases tree.order.chain r s t rt st with rs | sr
    · exact rs
    · rcases tree.order.forward s r sr with eq | srOrdinal
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (eq ▸ rLower)).elim
      · have cycle : M.mem s s := os.transitive r rLower s srOrdinal
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) s cycle).elim
  have rk := ((pred.2 r).mp rs).elim (fun eq => (KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ rLower)).elim) id
  have sameRoot := tree.map_root r t h k terminal kRoot rk kt
  subst k
  have owner : i = a ∨ M.mem a i := ((next a).mp as).elim Or.inr
    (fun eq => Or.inl (Z.1.eq_of_same_members a i eq).symm)
  obtain_dep ⟨p, move⟩ := (tree.move_domain i).mpr ⟨owner, s, hs, next⟩
  have submap {v w : M.Domain} (rv : Rd_entry_d r v T) (vw : Rd_entry_d v w T)
      (wt : Rd_entry_d w t T) : ∃ f, It_map_d G v w f := by
    apply maps.available v w vw
    intro x vx xw different blocked
    have rx := tree.order.trans r v x rv vx
    have xt := tree.order.trans x w t xw wt
    have eq : x = r := by
      rcases blocked with xa | same | drop
      · exact (tree.map_root r t h x terminal (Or.inl xa) rx xt).symm
      · exact (tree.map_root r t h x terminal (Or.inr same) rx xt).symm
      · exact tree.map_drop r t h x terminal drop rx xt
    have xv : Rd_entry_d x v T := eq.symm ▸ rv
    rcases tree.order.forward v x vx with same | vxOrdinal
    · exact different same.symm
    · rcases tree.order.forward x v xv with same | xvOrdinal
      · exact different same
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) x
          ((tree.order.ordinal.mem (tree.order.bound v x vx).2).transitive v vxOrdinal x xvOrdinal)
  obtain_dep ⟨e, he⟩ := submap (tree.order.refl r (tree.order.bound r t rt).1) rs st
  obtain_dep ⟨g, hg⟩ := submap rs st (tree.order.refl t ht)
  exact ⟨s, i, p, e, g, hs, as, next, pred, st, minimum, move, he, hg⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
