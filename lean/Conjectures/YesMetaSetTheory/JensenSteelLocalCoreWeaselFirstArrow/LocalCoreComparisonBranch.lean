import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # The first original arrow on the weasel branch in Jensen–Steel 6.1

The root order is reflexive and places `zero` before `one` by convention.
The actual maps distinguish the two roots. Separation on the original tree
order and ordinal minimization recover the first *nonroot* node on a branch
carrying an actual map from `zero`. Both factors of the terminal map already
occur in the original table.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- In the original exchange table for `(W, P, α)`, an actual active step
    returns to the weasel root exactly when its critical point is below `α`. -/
theoremₛ js_local_core_exchange_root_iff_l
    {zero one β T Q G E A Degrees N L D α i s k p κ ℓ F : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N)
    (exchange : Rd_entry_d zero α N) (successor : M.SuccessorOf s i)
    (predecessor : It_pred_d T k s) (move : Rd_entry_d i p E) (payload : It_payload_d p κ ℓ F) :
    k = zero ↔ M.mem κ α := by
  constructor
  · intro eq
    subst k
    obtain_dep ⟨⟨ν, row, κν⟩, _⟩ := (first i s p κ ℓ F successor move payload zero predecessor.1).mp predecessor
    exact tree.nus.2 zero ν α row exchange ▸ κν
  · intro below
    obtain_dep ⟨atOwner, j, hj, js⟩ := (tree.move_domain i).mp ⟨p, move⟩
    have hs : M.mem s β := Structure.SuccessorOf.eq Z.1 js successor ▸ hj
    have os := tree.order.ordinal.mem hs
    have oneS : M.mem one s := atOwner.elim (fun eq => eq ▸ successor.predecessor_mem)
      (fun lt => os.transitive i successor.predecessor_mem one lt)
    have zeroIn := os.transitive one oneS zero second.predecessor_mem
    have rootPred := (first i s p κ ℓ F successor move payload zero zeroIn).mpr
      ⟨⟨α, exchange, below⟩, fun h _ hz => (empty h hz).elim⟩
    exact predecessor.unique_l Z tree.order rootPred hs

/-- If the terminal map has source the weasel root, the least nonroot node
    on that branch is a successor with predecessor `zero`. The original
    terminal map factors through the two actual arrows. Any active payload
    at the first arrow has critical point below the original exchange cut. -/
theoremₛ js_local_core_weasel_first_arrow_l
    {ω zero one β T Q G E A Degrees N L D α t h : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (afterRoots : M.mem one t) (terminal : It_map_d G zero t h) :
    ∃ s i p f g, M.mem one s ∧ M.SuccessorOf s i ∧ It_pred_d T zero s ∧ Rd_entry_d s t T ∧
      Rd_entry_d i p E ∧ It_map_d G zero s f ∧ It_map_d G s t g ∧
      (∀ κ ℓ F, It_payload_d p κ ℓ F → M.mem κ α) ∧
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h := by
  have zOne : M.mem zero one := second.predecessor_mem
  have zOneTree := tree.root_order zero one (Or.inr rfl) zOne
  have noSecond (edge : Rd_entry_d one t T) : False := by
    have eq := tree.map_root zero t h one terminal (Or.inr rfl) zOneTree edge
    exact empty zero (eq.symm ▸ zOne)
  have ht := (tree.order.bound zero t (tree.map_order zero t h terminal)).2
  obtainₛ B, read := ⟪x ∈ β | one ∈ x ∧ Rd_entry_d(x, t, T)⟫
  have tB := (read t).mpr ⟨ht, afterRoots, tree.order.refl t ht⟩
  obtain_dep ⟨s, sB, least⟩ := tree.order.ordinal.wellOrder.least B
    (fun b hb => ((read b).mp hb).1) ⟨t, tB⟩
  obtain ⟨hs, oneS, st⟩ := (read s).mp sB
  have os := tree.order.ordinal.mem hs
  have excludeEarlier {k : M.Domain} (ks : M.mem k s) (oneK : M.mem one k) (kt : Rd_entry_d k t T) : False := by
    have kB := (read k).mpr ⟨tree.order.ordinal.transitive s hs k ks, oneK, kt⟩
    rcases least k kB with eq | sk
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s ((Z.1.eq_of_same_members s k eq).symm ▸ ks)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive k ks s sk)
  have successorExists : ∃ i, M.SuccessorOf s i := by
    rcases os.classify Z.1 with emptyS | ⟨i, _, successor⟩ | limit
    · exact (emptyS one oneS).elim
    · exact ⟨i, successor⟩
    · obtain_dep ⟨k, ks, ksTree, aboveOne⟩ := tree.order.cofinal s hs limit one oneS
      have kt := tree.order.trans k s t ksTree st
      exact (aboveOne.elim (fun eq => noSecond (eq.symm ▸ kt)) (fun oneK => excludeEarlier ks oneK kt)).elim
  obtain_dep ⟨i, successor⟩ := successorExists
  obtain_dep ⟨k, pred⟩ := tree.order.predecessor i s hs successor
  have hk := tree.order.ordinal.transitive s hs k pred.1
  have ksTree : Rd_entry_d k s T := (pred.2 k).mpr (Or.inr (tree.order.refl k hk))
  have kt := tree.order.trans k s t ksTree st
  have kZero : k = zero := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (os.mem pred.1) (os.mem oneS) with eq | kOne | oneK
    · exact (noSecond (eq ▸ kt)).elim
    · rcases (second k).mp kOne with kz | eq
      · exact (empty k kz).elim
      · exact Z.1.eq_of_same_members k zero eq
    · exact (excludeEarlier pred.1 oneK kt).elim
  subst k
  have zeroS : zero ≠ s := fun eq => empty one (eq.symm ▸ oneS)
  have hasMove : i = one ∨ M.mem one i := ((successor one).mp oneS).elim Or.inr
    (fun eq => Or.inl (Z.1.eq_of_same_members one i eq).symm)
  obtain_dep ⟨p, move⟩ := (tree.move_domain i).mpr ⟨hasMove, s, hs, successor⟩
  obtain_dep ⟨f, hf⟩ := maps.available zero s ksTree (by
    intro r _ rs rZero blocked
    rcases (pred.2 r).mp rs with eq | rz
    · subst r
      rcases blocked with rs | eq | drop
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive one oneS s rs)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) one (eq ▸ oneS)
      · exact zeroS (tree.map_drop zero t h s terminal drop ksTree st).symm
    · exact (tree.order.forward r zero rz).elim rZero (empty r))
  obtain_dep ⟨g, hg⟩ := maps.available s t st (by
    intro r sr rt rS blocked
    have srOrd := (tree.order.forward s r sr).elim (fun eq => (rS eq.symm).elim) id
    have oR := tree.order.ordinal.mem (tree.order.bound r t rt).1
    have oneR := oR.transitive s srOrd one oneS
    rcases blocked with rOne | eq | drop
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (oR.transitive one oneR r rOne)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) one (eq ▸ oneR)
    · have eq := tree.map_drop zero t h r terminal drop (tree.order.trans zero s r ksTree sr) rt
      exact empty one (eq ▸ oneR))
  exact ⟨s, i, p, f, g, oneS, successor, pred, st, move, hf, hg,
    fun κ ℓ F payload => (js_local_core_exchange_root_iff_l Z tree empty second first exchange successor pred move payload).mp rfl,
    maps.commute zero s t f g h hf hg terminal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
