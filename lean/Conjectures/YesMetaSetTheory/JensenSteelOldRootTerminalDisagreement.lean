import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCompatibility
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceComparison
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalDisagreement.CoverComparisonOldRootContradiction

theorem Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalDisagreement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top'
      κ K ℓ ℓ' F F' f τ τ' θ O O' Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (left : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z z β T Q G E A Degrees N L D)
    (right : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω z T Q G D)
    (rightMaps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (emptyRoot : ∀ x, ¬ M.mem x z) (oldRoot : M.mem r a)
    (afterRoots : M.mem a s) (rootApplied : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T' r s) (rightBranch : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t' T')
    (rootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z c₀ Q) (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c₀ W R₀)
    (leftLiteral : ∀ i b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I b)
    (oldRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r c Q) (rightRootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r c Q')
    (oldModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (sameOldSequence : ∃ B, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r B Seq ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r B Seq')
    (leftLast : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t d Q) (leftModel : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (rightLast : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t' d' Q') (rightModel : YesMetaZFC.SetTheory.Internal.Smem_d I d' Y' S')
    (oΩ : M.IsOrdinal Ω) (rootHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω W)
    (leftBound : ∀ i b V R, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b Q → YesMetaZFC.SetTheory.KPair_d M b V R → ¬ M.mem Ω V)
    (on : M.IsOrdinal n) (op : M.IsOrdinal p) (initial : M.MemberSubset p n)
    (leftLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d J n Y) (rightLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d J p Y')
    (leftHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d η Y) (rightHeight : YesMetaZFC.SetTheory.InnerModel.Ra_height_d δ Y')
    (leftTrace : ∃ B C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t B Seq ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t C Top ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d J η B ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d J η C)
    (rightTrace : ∃ B C, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t' B Seq' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t' C Top' ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d J δ B ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d J δ C)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (oκ : M.IsOrdinal κ) (ty : M.TransitiveSet Y)
    (leftContinuation : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G r t f)
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem F O) (leftAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem F' O') (rightAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y labels eval targetEval f)
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x f)
    (below : M.MemberSubset θ ℓ) (below' : M.MemberSubset θ ℓ')
    (tailFixed : ∀ x, M.mem x θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x τ)
    (tailFixed' : ∀ x, M.mem x θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x τ')
    (legs : ∀ g, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G r t f → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' r t' g →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d ZC ω κ X c Y d f ℓ F τ ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d ZC ω κ X c Y' d' g ℓ' F' τ' ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y' labels eval targetEval g ∧
      (∀ y, M.mem y Γ → (∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) ∧ (∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y g)) ∧
      ∀ x, M.mem x C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x g)
    (cover : ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) →
        YesMetaZFC.SetTheory.Fc_hull_d I ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ YesMetaZFC.SetTheory.Mc_iso_d H N F ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N)
    (disagree : ∀ g', YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' r t' g' →
      ∃ m v U W, M.mem m ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d m θ v ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v U F ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v W F' ∧ U ≠ W),
    (∃ q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z q T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q r T ∧ M.mem q D ∧ z ≠ q ∧
      (∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z i T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i r T → M.mem i D → q = i ∨ M.mem q i) ∧
      ∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z i T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i q T → M.mem i q → ∃ f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G z i f) ∨
    (∃ q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r q T' ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q t' T' ∧ M.mem q D' ∧ r ≠ q ∧
      (∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r i T' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i t' T' → M.mem i D' → q = i ∨ M.mem q i) ∧
      ∀ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r i T' → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i q T' → M.mem i q → ∃ f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' r i f) := by
  intro M ZC Z Kp I
  intro ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t' c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top' κ K ℓ ℓ' F F' f τ τ' θ O O' Γ C labels keys eval tuples targetKeys targetEval left right leftMaps rightMaps emptyRoot oldRoot afterRoots rootApplied rightBranch rootRow rootModel leftLiteral oldRow rightRootRow oldModel sameOldSequence leftLast leftModel rightLast rightModel oΩ rootHeight leftBound on op initial leftLevel rightLevel leftHeight rightHeight leftTrace rightTrace source oκ ty leftContinuation leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree sourceGraph targetGraph tupleSpace tableDomain leftRows lowerTrans leftFixed below below' tailFixed tailFixed' legs cover disagree
  rcases @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_old_root_contradiction_l M ZC ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t' c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top' κ K ℓ ℓ' F F' f τ τ' θ O O' Γ C labels keys eval tuples targetKeys targetEval left right leftMaps rightMaps emptyRoot oldRoot afterRoots rootApplied rightBranch rootRow rootModel leftLiteral oldRow rightRootRow oldModel sameOldSequence leftLast leftModel rightLast rightModel oΩ rootHeight leftBound on op initial leftLevel rightLevel leftHeight rightHeight leftTrace rightTrace source oκ ty leftContinuation leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree sourceGraph targetGraph tupleSpace tableDomain leftRows lowerTrans leftFixed below below' tailFixed tailFixed' legs cover disagree with h | h
  · obtain ⟨q, drop⟩ := h
    exact Or.inl ⟨q, drop.source, drop.reaches_tip, drop.drop, drop.strict, drop.least, drop.earlier_maps⟩
  · obtain ⟨q, drop⟩ := h
    exact Or.inr ⟨q, drop.source, drop.reaches_tip, drop.drop, drop.strict, drop.least, drop.earlier_maps⟩
