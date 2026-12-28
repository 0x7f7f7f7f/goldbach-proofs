import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstMovementPrefixExtension.CoverComparisonRightFirstMovement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CriticalBound

/-! # 比较枝的首动后继扩展

Jensen–Steel 5.6–5.7。沿同一原比较树从首动前的限制推进到包含首动行的限制。
原交换点给出末根到终点的临界点下界。本次活动载荷在所属模型中给出同一
下界的原关系证书，可接续较早步骤已有的下界证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_prefix_through_l
    {a β T Q G E A K N L D s : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (hs : M.mem s β) (ha : M.mem a s) :
    ∃ v U Q' G' E' A' K' N' L' D', M.SuccessorOf v s ∧
      Js_phalanx_tables_d Z a v U Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d v T Q G E A K N L D U Q' G' E' A' K' N' L' D' := by
  obtain_dep ⟨v, ov, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (tree.order.ordinal.mem hs)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov tree.order.ordinal with eq | hv | above
  · subst v
    refine ⟨β, T, Q, G, E, A, K, N, L, D, next, tree, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i j => ⟨fun ij => ⟨ij, (tree.order.bound i j ij).2⟩, And.left⟩
    · exact fun i c => ⟨fun ic => ⟨(tree.model_domain i).mpr ⟨c, ic⟩, ic⟩, And.right⟩
    · exact fun i j f => ⟨fun ij => ⟨(tree.order.bound i j (tree.map_order i j f ij)).2, ij⟩,
        And.right⟩
    · exact fun i p => ⟨fun ip => ⟨((tree.move_domain i).mp ⟨p, ip⟩).2, ip⟩, And.right⟩
    · exact fun j b => ⟨fun jb => ⟨(tree.applied_bound j b jb).1, jb⟩, And.right⟩
    · exact fun i k => ⟨fun ik => ⟨(tree.degree_domain i).mpr ⟨k, ik⟩, ik⟩, And.right⟩
    · exact fun i ν => ⟨fun iv => ⟨(tree.nu_domain i).mp ⟨ν, iv⟩, iv⟩, And.right⟩
    · exact fun i lambdaValue => ⟨fun il => ⟨(tree.lambda_domain i).mp ⟨lambdaValue, il⟩, il⟩, And.right⟩
    · exact fun i => ⟨fun hi => ⟨hi, (tree.drop_bound i hi).1⟩, And.left⟩
  · obtain_dep ⟨U, Q', G', E', A', K', N', L', D', smallTree, read⟩ :=
      tree.prefix_l Z hv ((next a).mpr (Or.inl ha))
    exact ⟨v, U, Q', G', E', A', K', N', L', D', next, smallTree, read⟩
  · rcases (next β).mp above with βs | same
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (tree.order.ordinal.transitive s hs β βs)).elim
    · have eq := Z.1.eq_of_same_members β s same
      subst β
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) s hs).elim

/-- 从已给的原树限制推进至指定后继。旧箭头和操作由原表逐项读回。
    新树序的最后一列由原树的实际前驱确定。 -/
theoremₛ Js_phalanx_restriction_d.extend_through_successor_l
    {a β T Q G E A K N L D s i k U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ : M.Domain}
    (before : Js_phalanx_restriction_d s T Q G E A K N L D U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (hs : M.mem s β) (ha : M.mem a s) (succ : M.SuccessorOf s i) (pred : It_pred_d T k s) :
    ∃ v V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁,
      Js_phalanx_tables_d Z a v V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
      Js_phalanx_restriction_d v T Q G E A K N L D V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
      It_pred_d V k s ∧ It_extension_d s i k U Q₀ G₀ E₀ v V Q₁ G₁ E₁ := by
  obtain_dep ⟨v, V, Q₁, G₁, E₁, A₁, K₁, N₁, L₁, D₁, next, smallTree, after⟩ :=
    js_phalanx_prefix_through_l Z tree hs ha
  have keep x (hx : M.mem x s) : M.mem x v := (next x).mpr (Or.inl hx)
  have newPred : It_pred_d V k s := by
    refine ⟨pred.1, fun x => ?_⟩
    exact (after.order x s).trans ((and_iff_left next.predecessor_mem).trans
      ((pred.2 x).trans (or_congr Iff.rfl
        ((after.order x k).trans (and_iff_left (keep k pred.1))).symm)))
  refine ⟨v, V, Q₁, G₁, E₁, A₁, K₁, N₁, L₁, D₁, smallTree, after, newPred, next,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro xy
      obtain ⟨old, yv⟩ := (after.order x y).mp xy
      rcases (next y).mp yv with ys | same
      · exact Or.inl ((before.order x y).mpr ⟨old, ys⟩)
      · have eq := Z.1.eq_of_same_members y s same
        subst y
        exact Or.inr ⟨rfl, ((pred.2 x).mp old).imp_right
          (fun xk => (before.order x k).mpr ⟨xk, pred.1⟩)⟩
    · rintro (xy | ⟨ys, row⟩)
      · obtain ⟨old, ys⟩ := (before.order x y).mp xy
        exact (after.order x y).mpr ⟨old, keep y ys⟩
      · subst y
        exact (after.order x s).mpr ⟨(pred.2 x).mpr
          (row.imp_right (fun xk => ((before.order x k).mp xk).1)), next.predecessor_mem⟩
  · intro x c xc
    obtain ⟨xs, old⟩ := (before.model x c).mp xc
    exact (after.model x c).mpr ⟨keep x xs, old⟩
  · intro x y f ys
    exact ((after.map x y f).trans (and_iff_right (keep y ys))).trans
      (((before.map x y f).trans (and_iff_right ys)).symm)
  · intro x p xp
    obtain ⟨⟨j, js, step⟩, old⟩ := (before.move x p).mp xp
    exact (after.move x p).mpr ⟨⟨j, keep j js, step⟩, old⟩
  · intro x p different
    constructor
    · intro xp
      obtain ⟨⟨j, jv, step⟩, old⟩ := (after.move x p).mp xp
      rcases (next j).mp jv with js | same
      · exact (before.move x p).mpr ⟨⟨j, js, step⟩, old⟩
      · have eq := Z.1.eq_of_same_members j s same
        subst j
        have ox := (tree.order.ordinal.mem hs).mem step.predecessor_mem
        exact (different (Structure.SuccessorOf.predecessor_eq Z.1 ox step succ)).elim
    · intro xp
      obtain ⟨⟨j, js, step⟩, old⟩ := (before.move x p).mp xp
      exact (after.move x p).mpr ⟨⟨j, keep j js, step⟩, old⟩

/-- 末根比较枝的首动行保留原所属模型、实际施加模型和同一坍塌超幂。
    原交换次序给出终点临界点的下界。所得后继可接续原前缀已有的下界。 -/
theoremₛ js_cover_comparison_last_root_first_movement_extension_l
    {ω a β T Q G E A K N L D h cut t g c W R d Y S μ μImage : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d Z ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (first : Js_first_exchange_d T E N) (oldRoot : M.mem h a) (exchange : Rd_entry_d h cut N)
    (oCut : M.IsOrdinal cut) (terminal : It_map_d G a t g)
    (rootRow : Rd_entry_d a c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g μ μImage) :
    M.MemberSubset cut μ ∧ (∀ x, M.mem x cut → Rd_entry_d x x g) ∧
    ∃ s i k b u q e p X P V Rᵥ y ℓ F J,
      M.mem s β ∧ M.mem a s ∧ Rd_entry_d s t T ∧ M.SuccessorOf s i ∧
      Rd_entry_d a k T ∧ It_pred_d T k s ∧ It_map_d G k s e ∧
      It_active_d Z ω b u q e p ∧ It_payload_d p μ ℓ F ∧ M.mem μ ℓ ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) u X P ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ J X P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) q V Rᵥ ∧ M.TransitiveSet V ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ F u q e ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e μ y ∧
      ∃ U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ v U' Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁,
        Js_phalanx_tables_d Z a s U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ ∧
        Js_phalanx_restriction_d s T Q G E A K N L D U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ ∧
        Js_phalanx_tables_d Z a v U' Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
        Js_phalanx_restriction_d v T Q G E A K N L D U' Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
        It_extension_d s i k U Q₀ G₀ E₀ v U' Q₁ G₁ E₁ ∧
        Rd_entry_d i b Q₀ ∧ Rd_entry_d k u Q₀ ∧ Rd_entry_d s q Q₁ ∧
        Rd_entry_d i p E₁ ∧ (∀ x, ¬ Rd_entry_d i x E₀) ∧ It_map_d G₁ k s e ∧
        It_step_d Z ω U' Q₁ G₁ E₁ i s ∧
        (∀ j f, Rd_entry_d j t T → It_map_d G₀ a j f →
          ∀ x, x = μ ∨ M.mem x μ → Rd_entry_d x x f) ∧
        ∀ γ, M.IsOrdinal γ → M.MemberSubset γ cut → It_critical_bound_d (kp_pair_l (ZF.modelsKP Z)) γ Q₀ E₀ →
          It_critical_bound_d (kp_pair_l (ZF.modelsKP Z)) γ Q₁ E₁ := by
  obtain_dep ⟨s, i, k, b, u, q, e, p, X, P, y, hs, ha, st, succ, ak, pred,
    ib, ku, sq, edge, move, active, parent, edgeCritical, earlier⟩ :=
    js_cover_comparison_first_movement_l Z tree maps steps limits literal (Or.inr rfl)
      terminal rootRow root tw tipRow target ty critical
  obtain_dep ⟨ℓ, F, J, V, Rᵥ, payload, μℓ, source, stage, tv, ultra⟩ :=
    js_local_core_right_active_payload_l Z sources literal ib ku sq parent edgeCritical active
  have hk : M.mem h k := (tree.order.forward a k ak).elim
    (fun eq => eq ▸ oldRoot)
    (fun lt => (tree.order.ordinal.mem (tree.order.bound a k ak).2).transitive a lt h oldRoot)
  have excluded := ((first i s p μ ℓ F succ move payload k pred.1).mp pred).2 h cut hk exchange
  have lower : M.MemberSubset cut μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oCut critical.ordinal with eq | lt | gt
    · exact fun x hx => eq ▸ hx
    · exact critical.ordinal.transitive cut lt
    · exact (excluded gt).elim
  obtain_dep ⟨U, Q₀, G₀, E₀, A₀, K₀, N₀, L₀, D₀, smallTree, before⟩ := tree.prefix_l Z hs ha
  obtain_dep ⟨v, U', Q₁, G₁, E₁, A₁, K₁, N₁, L₁, D₁, largeTree, after, newPred, extension⟩ :=
    before.extend_through_successor_l Z tree hs ha succ pred
  have sv := extension.1.predecessor_mem
  have oldOwner := (before.model i b).mpr ⟨succ.predecessor_mem, ib⟩
  have oldParent := (before.model k u).mpr ⟨pred.1, ku⟩
  have newOwner := extension.2.2.1 i b oldOwner
  have newParent := extension.2.2.1 k u oldParent
  have newStage := (after.model s q).mpr ⟨sv, sq⟩
  have newEdge := (after.map k s e).mpr ⟨sv, edge⟩
  have newMove := (after.move i p).mpr ⟨⟨s, sv, succ⟩, move⟩
  have fresh x (ix : Rd_entry_d i x E₀) : False := by
    obtain ⟨j, js, step⟩ := ((before.move i x).mp ix).1
    exact KP.mem_irrefl_d (ZF.modelsKP Z) s (Structure.SuccessorOf.eq Z.1 step succ ▸ js)
  have newStep : It_step_d Z ω U' Q₁ G₁ E₁ i s :=
    ⟨k, b, u, q, e, p, newPred, newOwner, newParent, newStage, newEdge, newMove, Or.inr active⟩
  obtain_dep ⟨O, Rₒ, owner, ownerTrans⟩ := literal i b ib
  obtain_dep ⟨_, μO, _, _, _⟩ := active.local_mem_l Z maps.omega ownerTrans owner payload
  refine ⟨lower, fun x hx => critical.fixed x (lower x hx), s, i, k, b, u, q, e, p, X, P, V, Rᵥ, y,
    ℓ, F, J, hs, ha, st, succ, ak, pred, edge, active, payload, μℓ, parent, source, stage, tv, ultra,
    edgeCritical, U, Q₀, G₀, E₀, A₀, K₀, N₀, L₀, D₀, v, U', Q₁, G₁, E₁, A₁, K₁, N₁, L₁, D₁,
    smallTree, before, largeTree, after, extension, oldOwner, oldParent, newStage, newMove, fresh, newEdge,
    newStep, ?_, ?_⟩
  · intro j f jt jf
    obtain ⟨js, old⟩ := (before.map a j f).mp jf
    exact earlier j f js jt old
  · intro γ oγ γCut oldBound
    have γμ : M.MemberSubset γ μ := fun x hx => lower x (γCut x hx)
    have γO := KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) oγ critical.ordinal γμ ownerTrans μO
    have localBound := It_lower_d.mem_l (kp_pair_l (ZF.modelsKP Z)) Z owner ownerTrans γO oγ μO γμ
    exact extension.critical_bound_l (kp_pair_l (ZF.modelsKP Z)) oldBound
      (it_payload_bound_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) largeTree.moves newMove payload newOwner owner.1 localBound)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
