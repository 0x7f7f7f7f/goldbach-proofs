import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalCriticalFixing.CoverComparisonOldRootTraceInputs
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.CoverComparisonFirstArrow
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.PhalanxExchangeTailFixed

/-! # Claim 5.6–5.7：旧根右原腿的共同秩段固定

右原腿的首个实际活动超幂给出临界点以下的固定性。早于该首动节点的原交换行
通过最早前驱法则约束后续尾图；尾图与首动超幂复合后仍固定同一低序数。共同
相对秩段遂把这项固定性传到旧根反证所需的公共支撑，而不假定右终点腿逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_cover_left_terminal_prefix_fixed_l
    {ω W R X P Y S c a d f h g x : M.Domain}
    (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (tx : M.TransitiveSet X)
    (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (middle : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a X P) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c a W X f) (tail : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a d X Y h)
    (last : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y g)
    (compose : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z g)
    (ox : M.IsOrdinal x) (fixed : Rd_entry_d x x g) : Rd_entry_d x x h := by
  obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x (last.1.1.input_mem_of_pairMember fixed)
  obtain_dep ⟨z, _, yz⟩ := tail.1.1.2.2 y hy
  have zx := last.1.1.1.2 x z x (compose x y z xy yz) fixed
  have xyOrd := first.ordinal_le_l (ZFC.models_zf_l V) hw tw tx root middle xy ox
  have oy := first.ordinal_l (ZFC.models_zf_l V) hw tw tx root middle xy ox
  have yxEntry : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x h := zx ▸ yz
  have yxOrd := tail.ordinal_le_l (ZFC.models_zf_l V) hw tx ty middle target yxEntry oy
  have yx := (ZFC.models_zf_l V).1.eq_of_same_members y x (fun q => ⟨yxOrd q, xyOrd q⟩)
  have xxEntry : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x x h := yx ▸ yxEntry
  exact xxEntry

/-- 首个实际活动超幂的临界点，以及该超幂终点模型对临界点以下序数的包含。 -/
private theoremₛ js_cover_right_first_edge_critical_l
    {ω a β T Q G E A K N L D r t s i p e h c X R μ ℓ F : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (sources : ∀ v b, Rd_entry_d v b Q → It_source_d (ZFC.models_zf_l V) ω b)
    (literal : ∀ v b, Rd_entry_d v b Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (payload : It_payload_d p μ ℓ F) :
    ∃ y b B U, Rd_entry_d s b Q ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b B U ∧ M.TransitiveSet B ∧
      M.mem μ B ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X e μ y := by
  obtain_dep ⟨k, u, a₀, b, e₀, p₀, pred, ownerRow, parentRow, stageRow, arrow, move, kind⟩ := step
  have eqPred := pred.unique_l (ZFC.models_zf_l V) tree.order start.predecessor start.node
  subst k
  have eqOperation := tree.moves.2 i p₀ p move start.operation
  have eqParent := tree.models.2 r a₀ c parentRow rootRow
  have eqArrow := js_phalanx_sparse_map_unique_l (ZFC.models_zf_l V) tree.maps arrow start.first_map
  subst p₀ a₀ e₀
  have active : It_active_d (ZFC.models_zf_l V) ω u c b e p := by
    rcases kind with ⟨empty, _, _, _⟩ | act
    · obtain_dep ⟨_, pair, _⟩ := payload
      obtain_dep ⟨q, _, _, _, read⟩ := pair
      exact (empty q ((read q).mpr (Or.inl rfl))).elim
    · exact act
  obtain_dep ⟨O, U, _, ownerModel, owner⟩ := (sources i u ownerRow).mem_l (ZFC.models_zf_l V) (literal i u ownerRow)
  obtain_dep ⟨X₀, R₀, _, rootModel, parent⟩ := (sources r c rootRow).mem_l (ZFC.models_zf_l V) (literal r c rootRow)
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootModel.1 root.1
  subst X₀ R₀
  obtain_dep ⟨B, P, middle, tB⟩ := literal s b stageRow
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l (ZFC.models_zf_l V) owner parent ownerModel root middle tB payload
  have ord := loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l V)) owner.transitive owner.code
  obtain_dep ⟨_, μO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have μℓ : M.mem μ ℓ := pre.1.2.2.2.2.1
  obtain_dep ⟨_, ownerμ⟩ := owner.rebase_l μO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l V) owner.omega owner.transitive ownerModel owner.theory μO ord.1)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l V) ownerμ parent ord.1
  have reverse : Ea_agree_d ω μ X O := fun n D A hn sp sub => (agree n D A hn sp sub).symm
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l V) owner loc
  have family := (loc.measures_l (ZFC.models_zf_l V) owner.omega (ownerμ.read_source_l (ZFC.models_zf_l V)) ownerμ.code ownerμ.theory powers).transfer_l agree
  have first := ultra.elementary_l (ZFC.models_zf_l V) root.1 middle.1
  obtain_dep ⟨v, vB, μv⟩ := first.1.1.2.2 μ source.cardinal_mem
  have crit := ultra.critical_l (ZFC.models_zf_l V) source family ownerμ reverse loc μℓ root middle μv
  have μInV : M.mem μ v :=
    Structure.IsOrdinal.mem_of_properSubset (ZFC.models_zf_l V).1 crit.ordinal crit.ordinal_image
      ⟨first.ordinal_le_l (ZFC.models_zf_l V) maps.omega source.transitive tB root middle μv crit.ordinal,
        fun eq => crit.moved ((ZFC.models_zf_l V).1.eq_of_same_members μ v eq)⟩ (KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) μ v)
  exact ⟨v, b, B, P, stageRow, middle, tB, tB v vB μ μInV, crit⟩

/-- 原交换行约束首动后的尾图；与首动超幂复合后，右终点腿固定临界点以下。 -/
private theoremₛ js_cover_right_original_leg_fixed_l
    {ω a β T Q G E A K N L D r t s i p e h c X R d Y S g μ ℓ F cut : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d (ZFC.models_zf_l V) ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d r cut N)
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (terminal : It_map_d G r t g) (payload : It_payload_d p μ ℓ F)
    (oμ : M.IsOrdinal μ) (oCut : M.IsOrdinal cut) (μCut : M.mem μ cut) :
    ∀ x, M.mem x μ → Rd_entry_d x x g := by
  obtain_dep ⟨y, b, B, U, stageRow, middle, tB, μB, crit⟩ :=
    js_cover_right_first_edge_critical_l V start tree maps step sources literal rootRow root payload
  have low : M.MemberSubset μ B := fun x hx => tB μ μB x hx
  have tailFixed := js_phalanx_exchange_tail_fixed_l (ZFC.models_zf_l V) tree maps steps limits sources literal
    first exchange start.predecessor.1 (Or.inr start.after_roots) oCut oμ
    (fun x hx => oCut.transitive μ μCut x hx) stageRow middle low t h start.tail_map
  intro x hx
  exact maps.commute r s t e h g start.first_map start.tail_map terminal x x x
    (crit.fixed x hx) (tailFixed x hx)

/-- 第 54 轮旧根反证的右秩段输入。右终点腿的逐点固定不再作为 `legs` 的
    子句，而由实际首动、原交换行和共同相对秩段推出。 -/
theoremₛ js_cover_old_root_contradiction_from_right_rank_l
    {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top'
      κ κImage K ℓ ℓ' F F' f τ τ' θ O O' Γ C Rank labels keys eval tuples targetKeys targetEval cut : M.Domain}
    (left : Js_phalanx_tables_d (ZFC.models_zf_l V) z β T Q G E A Degrees N L D)
    (right : Js_phalanx_tables_d (ZFC.models_zf_l V) a β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω z T Q G D)
    (rightMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T' Q' G' D')
    (rightSteps : ∀ i s, M.mem s β' → M.mem a s → M.SuccessorOf s i →
      It_step_d (ZFC.models_zf_l V) ω T' Q' G' E' i s)
    (rightLimits : ∀ s, M.mem s β' → M.mem a s → M.IsLimitOrdinal s → It_limit_d T' Q' G' s)
    (rightSources : ∀ i b, Rd_entry_d i b Q' → It_source_d (ZFC.models_zf_l V) ω b)
    (rightLiteral : ∀ i b, Rd_entry_d i b Q' → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (rightFirst : Js_first_exchange_d T' E' N') (rightExchange : Rd_entry_d r cut N')
    (oCut : M.IsOrdinal cut) (κCut : M.mem κ cut)
    (rightMovement : ∀ g, It_map_d G' r t' g →
      ∃ operationIndex operationCode edgeMap tailMap,
        Js_cover_branch_start_d a β' T' G' E' r t' s operationIndex operationCode edgeMap tailMap ∧
        It_step_d (ZFC.models_zf_l V) ω T' Q' G' E' operationIndex s ∧
        It_payload_d operationCode κ ℓ' F')
    (emptyRoot : ∀ x, ¬ M.mem x z) (oldRoot : M.mem r a)
    (afterRoots : M.mem a s) (rootApplied : It_pred_d T' r s) (rightBranch : Rd_entry_d s t' T')
    (rootRow : Rd_entry_d z c₀ Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c₀ W R₀)
    (leftLiteral : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (oldRow : Rd_entry_d r c Q) (rightRootRow : Rd_entry_d r c Q')
    (oldModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (sameOldSequence : ∃ B, Rd_entry_d r B Seq ∧ Rd_entry_d r B Seq')
    (leftLast : Rd_entry_d t d Q) (leftModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (rightLast : Rd_entry_d t' d' Q') (rightModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d' Y' S')
    (oΩ : M.IsOrdinal Ω) (rootHeight : Ra_height_d Ω W)
    (leftBound : ∀ i b V R, Rd_entry_d i b Q → KPair_d M b V R → ¬ M.mem Ω V)
    (on : M.IsOrdinal n) (op : M.IsOrdinal p) (initial : M.MemberSubset p n)
    (leftLevel : Ja_value_d J n Y) (rightLevel : Ja_value_d J p Y')
    (leftHeight : Ra_height_d η Y) (rightHeight : Ra_height_d δ Y')
    (leftTrace : ∃ B C, Rd_entry_d t B Seq ∧ Rd_entry_d t C Top ∧
      Je_seq_passive_cut_d J η B ∧ Js_stack_top_rows_d J η C)
    (rightTrace : ∃ B C, Rd_entry_d t' B Seq' ∧ Rd_entry_d t' C Top' ∧
      Je_seq_passive_cut_d J δ B ∧ Js_stack_top_rows_d J δ C)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ) (ty : M.TransitiveSet Y)
    (leftContinuation : It_map_d G r t f)
    (terminalCritical : ∀ h k, It_map_d G z r h → It_comp_d h f k →
      Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W k κ κImage)
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem F O) (leftAgree : Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem F' O') (rightAgree : Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (lowerTrans : M.TransitiveSet C) (supportBelow : M.MemberSubset C Rank)
    (rankInSource : M.mem Rank X) (rankSource : Vr_d X κ Rank)
    (rankInTarget : M.mem Rank Y) (rankTarget : Vr_d Y κ Rank)
    (below : M.MemberSubset θ ℓ) (below' : M.MemberSubset θ ℓ')
    (tailFixed : ∀ x, M.mem x θ → Rd_entry_d x x τ)
    (tailFixed' : ∀ x, M.mem x θ → Rd_entry_d x x τ')
    (legs : ∀ g, It_map_d G r t f → It_map_d G' r t' g →
      Js_cover_measure_leg_d V ω κ X c Y d f ℓ F τ ∧
      Js_cover_measure_leg_d V ω κ X c Y' d' g ℓ' F' τ' ∧
      Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y' labels eval targetEval g ∧
      (∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g)))
    (cover : ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ Mc_iso_d H N F ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N)
    (disagree : ∀ g', It_map_d G' r t' g' →
      ∃ m v U W, M.mem m ω ∧ Fn0_d m θ v ∧ Rd_entry_d v U F ∧ Rd_entry_d v W F' ∧ U ≠ W) :
    (∃ q, Js_cover_first_drop_d T G D z r q) ∨ (∃ q, Js_cover_first_drop_d T' G' D' r t' q) := by
  rcases js_cover_old_root_terminal_or_first_drop_l (ZFC.models_zf_l V) left right leftMaps rightMaps emptyRoot oldRoot
      afterRoots rootApplied rightBranch rootRow rootModel leftLiteral oldRow rightRootRow oldModel
      sameOldSequence leftLast leftModel rightLast rightModel oΩ rootHeight leftBound on op initial
      leftLevel rightLevel leftHeight rightHeight leftTrace rightTrace with drop | drop | terminal
  · exact Or.inl drop
  · exact Or.inr drop
  · obtain_dep ⟨h, g, hMap, gMap, _, _, _, _, _, _, carrierEq, codeEq, codeS, _⟩ := terminal
    have hTyped := leftMaps.typed z r h c₀ W R₀ c X R hMap rootRow oldRow rootModel.1 oldModel.1
    have fTyped := leftMaps.typed r t f c X R d Y S leftContinuation oldRow leftLast oldModel.1 leftModel.1
    obtain_dep ⟨k, kTyped, hfComp⟩ := it_comp_elementary_l (ZFC.models_zf_l V) hTyped fTyped
    have critical := terminalCritical h k hMap hfComp
    obtain_dep ⟨W₀, R₁, wModel, rootTrans⟩ := leftLiteral z c₀ rootRow
    obtain ⟨rootCarrier, _⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) wModel.1 rootModel.1
    subst W₀
    have fixedBelow : ∀ x, M.mem x κ → Rd_entry_d x x f := by
      intro x hx
      exact js_cover_left_terminal_prefix_fixed_l V leftMaps.omega
        rootTrans source.transitive ty rootModel oldModel leftModel
        hTyped fTyped kTyped
        (fun x y z xy yz => (hfComp.2 x z).mpr ⟨y, xy, yz⟩)
        (critical.ordinal.mem hx) (critical.fixed x hx)
    obtain_dep ⟨κLeft, _, criticalImage⟩ := fTyped.1.1.2.2 κ source.cardinal_mem
    have rankFixed := Smap_d.rank_fixed_l (ZFC.models_zf_l V) leftMaps.omega source.transitive ty
      oldModel leftModel fTyped criticalImage fixedBelow rankInSource rankSource
      rankInTarget rankTarget
    have leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f :=
      fun x hx => rankFixed x (supportBelow x hx)
    obtain ⟨leftLeg, rightLeg, rightRows, common⟩ := legs g leftContinuation gMap
    subst Y' d' S'
    obtain_dep ⟨operationIndex, operationCode, edgeMap, tailMap,
      rightStart, rightStep, rightPayload⟩ := rightMovement g gMap
    have rightFixedBelow : ∀ x, M.mem x κ → Rd_entry_d x x g :=
      js_cover_right_original_leg_fixed_l V right rightMaps rightSteps rightLimits
        rightSources rightLiteral rightFirst rightExchange rightStart rightStep rightRootRow oldModel
        rightLast rightModel ty gMap rightPayload oκ oCut κCut
    have gTyped := rightMaps.typed r t' g c X R d Y S gMap rightRootRow rightLast oldModel.1 leftModel.1
    obtain_dep ⟨κRight, _, rightCriticalImage⟩ := gTyped.1.1.2.2 κ source.cardinal_mem
    have rightRankFixed := Smap_d.rank_fixed_l (ZFC.models_zf_l V) rightMaps.omega source.transitive ty
      oldModel leftModel gTyped rightCriticalImage rightFixedBelow
      rankInSource rankSource rankInTarget rankTarget
    have rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g :=
      fun x hx => rightRankFixed x (supportBelow x hx)
    obtain_dep ⟨_, _, _, _, _, agree⟩ := js_cover_comparison_original_extenders_l V source oκ oldModel
      leftModel ty leftLeg rightLeg leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
      sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans leftFixed
      rightFixed below below' tailFixed tailFixed' cover
    obtain_dep ⟨m, v, U, W, hm, hv, rowU, rowW, different⟩ := disagree g gMap
    exact (different (agree m v U W hm hv rowU rowW)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
