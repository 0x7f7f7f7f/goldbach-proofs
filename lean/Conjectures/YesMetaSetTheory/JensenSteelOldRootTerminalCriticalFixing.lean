import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalDisagreement.CoverComparisonOldRootContradiction
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalCriticalFixing.CoverComparisonOldRootTraceInputs

theorem Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalCriticalFixing :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  ∀ {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top'
      κ κImage K ℓ ℓ' F F' f τ τ' θ O O' Γ C Rank labels keys eval tuples targetKeys targetEval : M.Domain}
    (left : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z z β T Q G E A Degrees N L D)
    (right : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω z T Q G D)
    (rightMaps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (emptyRoot : ∀ x, ¬ M.mem x z) (oldRoot : M.mem r a)
    (afterRoots : M.mem a s) (rootApplied : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T' r s) (rightBranch : Row s t' T')
    (rootRow : Row z c₀ Q) (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c₀ W R₀)
    (leftLiteral : ∀ i b, Row i b Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I b)
    (oldRow : Row r c Q) (rightRootRow : Row r c Q')
    (oldModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (sameOldSequence : ∃ B, Row r B Seq ∧ Row r B Seq')
    (leftLast : Row t d Q) (leftModel : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (rightLast : Row t' d' Q') (rightModel : YesMetaZFC.SetTheory.Internal.Smem_d I d' Y' S')
    (oΩ : M.IsOrdinal Ω) (rootHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω W)
    (leftBound : ∀ i b V R, Row i b Q → YesMetaZFC.SetTheory.KPair_d M b V R → ¬ M.mem Ω V)
    (on : M.IsOrdinal n) (op : M.IsOrdinal p) (initial : M.MemberSubset p n)
    (leftLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d J n Y) (rightLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d J p Y')
    (leftHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d η Y) (rightHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ Y')
    (leftTrace : ∃ B C, Row t B Seq ∧ Row t C Top ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d J η B ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d J η C)
    (rightTrace : ∃ B C, Row t' B Seq' ∧ Row t' C Top' ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d J δ B ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d J δ C)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (oκ : M.IsOrdinal κ) (ty : M.TransitiveSet Y)
    (leftContinuation : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G r t f)
    (terminalCritical : ∀ h k, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G z r h → YesMetaZFC.SetTheory.LargeCardinal.It_comp_d h f k →
      YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W k κ κImage)
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem F O) (leftAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem F' O') (rightAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y labels eval targetEval f)
    (lowerTrans : M.TransitiveSet C) (supportBelow : M.MemberSubset C Rank)
    (rankInSource : M.mem Rank X) (rankSource : YesMetaZFC.SetTheory.Vr_d X κ Rank)
    (rankInTarget : M.mem Rank Y) (rankTarget : YesMetaZFC.SetTheory.Vr_d Y κ Rank)
    (below : M.MemberSubset θ ℓ) (below' : M.MemberSubset θ ℓ')
    (tailFixed : ∀ x, M.mem x θ → Row x x τ)
    (tailFixed' : ∀ x, M.mem x θ → Row x x τ')
    (legs : ∀ g, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G r t f → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' r t' g →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κ X c Y d f ℓ F τ ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V ω κ X c Y' d' g ℓ' F' τ' ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y' labels eval targetEval g ∧
      (∀ y, M.mem y Γ → (∃ x, Row x y f) ∧ (∃ x, Row x y g)) ∧
      ∀ x, M.mem x C → Row x x g)
    (cover : ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Row x y f) →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ YesMetaZFC.SetTheory.Mc_iso_d H N F ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N)
    (disagree : ∀ g', YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' r t' g' →
      ∃ m v U W, M.mem m ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d m θ v ∧ Row v U F ∧ Row v W F' ∧ U ≠ W),
    (∃ q, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_first_drop_d T G D z r q) ∨ (∃ q, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_first_drop_d T' G' D' r t' q) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_old_root_contradiction_from_terminal_critical_l
