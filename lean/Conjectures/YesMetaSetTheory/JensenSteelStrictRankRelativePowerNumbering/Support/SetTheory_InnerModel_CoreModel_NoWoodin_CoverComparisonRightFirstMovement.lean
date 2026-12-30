import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonOldRootActive
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreActivePayload
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 实际比较图的首个移动后继

Jensen–Steel 5.6 的右侧原树。原终点图的临界点首次在活动后继移动。
用原交换表决定施加前驱，再识别同一原枝上的首个非根后继。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_fixed_through_prefix_l
    {ω c W R a X P d Y S f h g x : M.Domain}
    (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (initial : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c a W X f) (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X Y h) (last : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y g)
    (compose : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z g)
    (ox : M.IsOrdinal x) (fixed : Rd_entry_d x x g) : Rd_entry_d x x f := by
  obtain_dep ⟨y, hy, xy⟩ := initial.1.1.2.2 x (last.1.1.input_mem_of_pairMember fixed)
  obtain_dep ⟨z, _, yz⟩ := tail.1.1.2.2 y hy
  have eq := last.1.1.1.2 x z x (compose x y z xy yz) fixed
  have subset := initial.ordinal_le_l Z hw tw tx root middle xy ox
  have oy := initial.ordinal_l Z hw tw tx root middle xy ox
  have back := tail.ordinal_le_l Z hw tx ty middle target (eq ▸ yz) oy
  exact Z.1.eq_of_same_members y x (fun q => ⟨back q, subset q⟩) ▸ xy

/-- 在同一原终点枝上定位首个移动阶段。极限处用原入腿代表排除提前移动，
    后继的活动性和临界点由该后继的实际图得到。 -/
theoremₛ js_cover_comparison_first_movement_l
    {ω a β T Q G E A K N L D r t g c W R d Y S μ μImage : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (isRoot : M.mem r a ∨ r = a) (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g μ μImage) :
    ∃ s i k b v q e p X P y, M.mem s β ∧ M.mem a s ∧ Rd_entry_d s t T ∧ M.SuccessorOf s i ∧
      Rd_entry_d r k T ∧ It_pred_d T k s ∧ Rd_entry_d i b Q ∧ Rd_entry_d k v Q ∧ Rd_entry_d s q Q ∧
      It_map_d G k s e ∧
      Rd_entry_d i p E ∧ It_active_d Z ω b v q e p ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) v X P ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e μ y ∧
      ∀ v u, M.mem v s → Rd_entry_d v t T → It_map_d G r v u →
        ∀ x, x = μ ∨ M.mem x μ → Rd_entry_d x x u := by
  let order := tree.order
  have rt := tree.map_order r t g terminal
  obtain ⟨hr, ht⟩ := order.bound r t rt
  have tr := order.refl t ht
  have last := maps.typed r t g c W R d Y S terminal rootRow tipRow root.1 target.1
  have leg {v w : M.Domain} (rv : Rd_entry_d r v T) (vw : Rd_entry_d v w T)
      (wt : Rd_entry_d w t T) : ∃ f, It_map_d G v w f := by
    apply maps.available v w vw
    intro j vj jw different blocked
    have rj := order.trans r v j rv vj
    have jt := order.trans j w t jw wt
    have eq : j = r := by
      rcases blocked with ja | same | drop
      · exact (tree.map_root r t g j terminal (Or.inl ja) rj jt).symm
      · exact (tree.map_root r t g j terminal (Or.inr same) rj jt).symm
      · exact tree.map_drop r t g j terminal drop rj jt
    have jv : Rd_entry_d j v T := eq.symm ▸ rv
    rcases order.forward v j vj with same | vjOrdinal
    · exact different same.symm
    · rcases order.forward j v jv with same | jvOrdinal
      · exact different same
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) j
          ((order.ordinal.mem (order.bound v j vj).2).transitive v vjOrdinal j jvOrdinal)
  have movedUp : M.mem μ μImage := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · have le := last.ordinal_le_l Z maps.omega tw ty root target critical.image critical.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) μImage (le μImage gt)).elim
  obtainₛ B, read := ⟪v ∈ β | Rd_entry_d(v, t, T) ∧ ∃ f y,
    It_map_d(G, r, v, f) ∧ Rd_entry_d(μ, y, f) ∧ μ ∈ y⟫
  have tB := (read t).mpr ⟨ht, tr, g, μImage, terminal, critical.image, movedUp⟩
  obtain_dep ⟨s, sB, least⟩ := order.ordinal.wellOrder.least B
    (fun v hv => ((read v).mp hv).1) ⟨t, tB⟩
  obtain_dep ⟨hs, st, f, y, rsf, μy, μInY⟩ := (read s).mp sB
  have os := order.ordinal.mem hs
  have rs := tree.map_order r s f rsf
  have noEarlier {v : M.Domain} (vs : M.mem v s) (vB : M.mem v B) : False := by
    rcases least v vB with same | sv
    · have eq := Z.1.eq_of_same_members s v same
      exact KP.mem_irrefl_d (ZF.modelsKP Z) s (eq.symm ▸ vs)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive v vs s sv)
  have earlier v u (vs : M.mem v s) (vt : Rd_entry_d v t T) (rvu : It_map_d G r v u) :
      Rd_entry_d μ μ u := by
    have hv := (order.bound v t vt).1
    obtain_dep ⟨a₀, va⟩ := (tree.model_domain v).mp hv
    obtain_dep ⟨X, P, middle, tx⟩ := literal v a₀ va
    have map := maps.typed r v u c W R a₀ X P rvu rootRow va root.1 middle.1
    obtain_dep ⟨w, _, μw⟩ := map.1.1.2.2 μ critical.source
    have ow := map.ordinal_l Z maps.omega tw tx root middle μw critical.ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal ow with eq | up | down
    · exact eq.symm ▸ μw
    · exact (noEarlier vs ((read v).mpr ⟨hv, vt, u, w, rvu, μw, up⟩)).elim
    · have le := map.ordinal_le_l Z maps.omega tw tx root middle μw critical.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) w (le w down)).elim
  obtain_dep ⟨q, sq⟩ := (tree.model_domain s).mp hs
  obtain_dep ⟨V, U, stage, tv⟩ := literal s q sq
  have intoStage := maps.typed r s f c W R q V U rsf rootRow sq root.1 stage.1
  have low v u b X P (vt : Rd_entry_d v t T) (rvu : It_map_d G r v u)
      (vb : Rd_entry_d v b Q) (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X P) (tx : M.TransitiveSet X) :
      ∀ x, M.mem x μ → Rd_entry_d x x u := by
    obtain_dep ⟨h, vth⟩ := leg (tree.map_order r v u rvu) vt tr
    have first := maps.typed r v u c W R b X P rvu rootRow vb root.1 middle.1
    have tail := maps.typed v t h b X P d Y S vth vb tipRow middle.1 target.1
    exact fun x hx => js_cover_fixed_through_prefix_l Z maps.omega tw tx ty root middle target
      first tail last (maps.commute r v t u h g rvu vth terminal) (critical.ordinal.mem hx) (critical.fixed x hx)
  have notRoot (bound : M.mem s a ∨ s = a) : False := by
    have eq := tree.map_root r s f s rsf bound rs (order.refl s hs)
    subst s
    have sameCode := tree.models.2 r q c sq rootRow
    subst q
    obtain ⟨sameV, sameU⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) stage.1 root.1
    subst V U
    obtain_dep ⟨z, _, yz⟩ := intoStage.1.1.2.2 y (intoStage.1.1.output_mem_of_pairMember μy)
    have zy := intoStage.1.1.1.2 μ z y (maps.commute r r r f f f rsf rsf rsf μ y z μy yz) μy
    have same := intoStage.1.2 μ y y μy (zy ▸ yz)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (same.symm ▸ μInY)
  have afterRoots : M.mem a s := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (order.ordinal.mem tree.last_root) os with eq | lt | gt
    · exact (notRoot (Or.inr eq.symm)).elim
    · exact lt
    · exact (notRoot (Or.inl gt)).elim
  have hasSuccessor : ∃ i, M.SuccessorOf s i := by
    rcases os.classify Z.1 with empty | ⟨i, _, succ⟩ | limit
    · exact (empty a afterRoots).elim
    · exact ⟨i, succ⟩
    · obtain_dep ⟨v, vs, vst, j, vjs, x, xμ⟩ := limits s hs afterRoots limit q V U sq stage.1.1 μ
        (tv y (intoStage.1.1.output_mem_of_pairMember μy) μ μInY)
      have vt := order.trans v s t vst st
      have hv := (order.bound v t vt).1
      have rv : Rd_entry_d r v T := by
        rcases order.chain r v s rs vst with forward | backward
        · exact forward
        · have same := tree.map_root v s j r vjs isRoot backward rs
          exact same ▸ order.refl v hv
      obtain_dep ⟨a₀, va⟩ := (tree.model_domain v).mp hv
      obtain_dep ⟨X, P, middle, tx⟩ := literal v a₀ va
      obtain_dep ⟨u, rvu⟩ := leg (order.refl r hr) rv vt
      have μμ := earlier v u vs vt rvu
      have first := maps.typed r v u c W R a₀ X P rvu rootRow va root.1 middle.1
      have edge := maps.typed v s j a₀ X P q V U vjs va sq middle.1 stage.1
      obtain_dep ⟨y', _, μy'⟩ := edge.1.1.2.2 μ (first.1.1.output_mem_of_pairMember μμ)
      have equal := intoStage.1.1.1.2 μ y' y
        (maps.commute r v s u j f rvu vjs rsf μ μ y' μμ μy') μy
      have xInμ := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega middle stage edge xμ (equal ▸ μy')).mpr μInY
      have xx := low v u a₀ X P vt rvu va middle tx x xInμ
      have xToμ := maps.commute r v s u j f rvu vjs rsf x x μ xx xμ
      have xxStage := low s f q V U st rsf sq stage tv x xInμ
      have same := intoStage.1.1.1.2 x μ x xToμ xxStage
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) μ (same.symm ▸ xInμ)).elim
  obtain_dep ⟨i, succ⟩ := hasSuccessor
  obtain_dep ⟨k, b, v, q₀, e, p, pred, ib, kv, sq₀, ke, move, kind⟩ := steps i s hs afterRoots succ
  have same := tree.models.2 s q₀ q sq₀ sq
  subst q₀
  have rBefore := isRoot.elim (os.transitive a afterRoots r) (fun eq => eq.symm ▸ afterRoots)
  have rk := ((pred.2 r).mp rs).resolve_left (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ rBefore))
  have ks := tree.map_order k s e ke
  have kt := order.trans k s t ks st
  obtain_dep ⟨u, rku⟩ := leg (order.refl r hr) rk kt
  obtain_dep ⟨X, P, middle, tx⟩ := literal k v kv
  have μμ := earlier k u pred.1 kt rku
  have first := maps.typed r k u c W R v X P rku rootRow kv root.1 middle.1
  have edge := maps.typed k s e v X P q V U ke kv sq middle.1 stage.1
  have μX := first.1.1.output_mem_of_pairMember μμ
  obtain_dep ⟨y', _, μy'⟩ := edge.1.1.2.2 μ μX
  have equal := intoStage.1.1.1.2 μ y' y
    (maps.commute r k s u e f rku ke rsf μ μ y' μμ μy') μy
  have μEdge : Rd_entry_d μ y e := equal ▸ μy'
  have different : μ ≠ y := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) μ (eq.symm ▸ μInY)
  have active : It_active_d Z ω b v q e p := by
    rcases kind with ⟨_, _, _, identity⟩ | active
    · exact (different (identity μ y μEdge)).elim
    · exact active
  have edgeFixed x (hx : M.mem x μ) : Rd_entry_d x x e := by
    have xx := low k u v X P kt rku kv middle tx x hx
    obtain_dep ⟨y₀, _, xy₀⟩ := edge.1.1.2.2 x (first.1.1.output_mem_of_pairMember xx)
    have image := maps.commute r k s u e f rku ke rsf x x y₀ xx xy₀
    have same := intoStage.1.1.1.2 x y₀ x image (low s f q V U st rsf sq stage tv x hx)
    exact same ▸ xy₀
  refine ⟨s, i, k, b, v, q, e, p, X, P, y, hs, afterRoots, st, succ, rk, pred,
    ib, kv, sq, ke, move, active, middle,
    ⟨critical.ordinal, μX, edge.ordinal_l Z maps.omega tx tv middle stage μEdge critical.ordinal,
      μEdge, different, edgeFixed⟩, ?_⟩
  intro v₀ u₀ vs vt rvu x bound
  rcases bound with rfl | hx
  · exact earlier v₀ u₀ vs vt rvu
  · obtain_dep ⟨b₀, vb⟩ := (tree.model_domain v₀).mp (order.bound v₀ t vt).1
    obtain_dep ⟨X₀, P₀, model, trans⟩ := literal v₀ b₀ vb
    exact low v₀ u₀ b₀ X₀ P₀ vt rvu vb model trans x hx

/-- 若原旧根的交换点超过终点图的临界点，则首个移动后继只能直接施加于
    该根。同枝的首箭头由此获得实际载荷和原坍塌超幂。 -/
theoremₛ Js_cover_branch_start_d.payload_at_terminal_critical_l
    {ω a β T Q G E A K N L D r t g s i p e h c W R d Y S μ μImage ν : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d Z ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (isRoot : M.mem r a ∨ r = a) (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g μ μImage)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d r ν N) (below : M.mem μ ν) :
    ∃ ℓ F K₀ b V U y, It_payload_d p μ ℓ F ∧ M.mem μ ℓ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ W R ∧
      Rd_entry_d s b Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b V U ∧ M.TransitiveSet V ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ F c b e ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e μ y := by
  obtain_dep ⟨v, j, k, owner, parent, b, f, q, X, P, y, _, _, vt, next, rk, pred, jOwner, kParent, vb,
    edge, move, active, model, edgeCritical, _⟩ :=
    js_cover_comparison_first_movement_l Z tree maps steps limits literal isRoot terminal rootRow root tw
      tipRow target ty critical
  obtain_dep ⟨ℓ, F, K₀, V, U, payload, μℓ, source, tipModel, tV, ultra⟩ :=
    js_local_core_right_active_payload_l Z sources literal jOwner kParent vb model edgeCritical active
  have eqRoot : r = k := by
    rcases tree.order.forward r k rk with eq | rkOrdinal
    · exact eq
    · exact ((((first j v q μ ℓ F next move payload k pred.1).mp pred).2 r ν rkOrdinal exchange) below).elim
  subst k
  have sameSuccessor {i₁ i₂ : M.Domain} (p₁ : It_pred_d T r i₁) (p₂ : It_pred_d T r i₂)
      (i₁₂ : Rd_entry_d i₁ i₂ T) : i₁ = i₂ := by
    rcases (p₂.2 i₁).mp i₁₂ with eq | back
    · exact eq
    · rcases tree.order.forward i₁ r back with eq | lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (eq ▸ p₁.1)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i₁
          ((tree.order.ordinal.mem (tree.order.bound i₁ i₂ i₁₂).1).transitive r p₁.1 i₁ lt)).elim
  have eqNode : v = s := (tree.order.chain v s t vt start.on_branch).elim
    (sameSuccessor pred start.predecessor) (fun edge => (sameSuccessor start.predecessor pred edge).symm)
  subst v
  have eqStage := Structure.SuccessorOf.predecessor_eq Z.1
    ((tree.order.ordinal.mem start.node).mem next.predecessor_mem) next start.successor
  subst j
  have eqMove := tree.moves.2 i q p move start.operation
  have eqArrow := js_phalanx_sparse_map_unique_l Z tree.maps edge start.first_map
  have eqModel := tree.models.2 r parent c kParent rootRow
  subst q f parent
  obtain ⟨eqW, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model.1 root.1
  subst X P
  exact ⟨ℓ, F, K₀, b, V, U, y, payload, μℓ, source, vb, tipModel, tV, ultra, edgeCritical⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
