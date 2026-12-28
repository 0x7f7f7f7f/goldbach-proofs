import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalDisagreement.CoverComparisonOldRootContradiction
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # Claim 5.6–5.7：旧根终点的临界点固定输入

旧根终点给出从原根到旧根的实际无下降腿。把这条腿与旧根到共同终点的
原腿复合，终点临界点以下的固定性经序数不下降性传回后一条腿。共同支撑
若包含于源和目标共同的相对秩段，就不必再把整条后腿的逐点固定性作为旧根反证的前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_cover_old_root_terminal_prefix_fixed_l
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

/-- 终点复合腿的临界点计算固定低序数。共同相对秩段把这条
    固定性传到反证所需的传递支撑。 -/
theoremₛ js_cover_old_root_contradiction_from_terminal_critical_l
    {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top'
      κ κImage K ℓ ℓ' F F' f τ τ' θ O O' Γ C Rank labels keys eval tuples targetKeys targetEval : M.Domain}
    (left : Js_phalanx_tables_d (ZFC.models_zf_l V) z β T Q G E A Degrees N L D)
    (right : Js_phalanx_tables_d (ZFC.models_zf_l V) a β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω z T Q G D)
    (rightMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T' Q' G' D')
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
      (∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g)) ∧
      ∀ x, M.mem x C → Rd_entry_d x x g)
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
      exact js_cover_old_root_terminal_prefix_fixed_l V leftMaps.omega
        rootTrans source.transitive ty rootModel oldModel leftModel
        hTyped fTyped kTyped
        (fun x y z xy yz => (hfComp.2 x z).mpr ⟨y, xy, yz⟩)
        (critical.ordinal.mem hx) (critical.fixed x hx)
    obtain_dep ⟨κ', _, criticalImage⟩ := fTyped.1.1.2.2 κ source.cardinal_mem
    have rankFixed := Smap_d.rank_fixed_l (ZFC.models_zf_l V) leftMaps.omega source.transitive ty
      oldModel leftModel fTyped criticalImage fixedBelow rankInSource rankSource
      rankInTarget rankTarget
    have leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f :=
      fun x hx => rankFixed x (supportBelow x hx)
    obtain ⟨leftLeg, rightLeg, rightRows, common, rightFixed⟩ := legs g leftContinuation gMap
    subst Y' d' S'
    obtain_dep ⟨_, _, _, _, _, agree⟩ := js_cover_comparison_original_extenders_l V source oκ oldModel
      leftModel ty leftLeg rightLeg leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
      sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans leftFixed
      rightFixed below below' tailFixed tailFixed' cover
    obtain_dep ⟨m, v, U, W, hm, hv, rowU, rowW, different⟩ := disagree g gMap
    exact (different (agree m v U W hm hv rowU rowW)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
