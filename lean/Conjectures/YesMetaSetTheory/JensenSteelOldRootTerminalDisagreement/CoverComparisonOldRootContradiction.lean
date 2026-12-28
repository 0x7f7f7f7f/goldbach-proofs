import Conjectures.YesMetaSetTheory.JensenSteelOldRootTerminalDisagreement.CoverComparisonOldRootTerminal
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCompatibility

/-! # 旧根比较分支上的扩张子相容反证

《K without the measurable》5.6–5.7。旧根终点或首处下降给出三条候选：左腿
首处下降、右腿首处下降，或两条无下降原腿到达共同终点。在最后一条分支上，
旧根处的两张原迭代箭头在同一支撑上读取两条有测度的迭代腿；厚交与实际坍塌壳
见证把它们限制为同一个源内限制，因此实际首处分歧不可能出现。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 真实原比较的旧根分支。旧根终点或首处下降的三条候选中，两条无下降原腿
    到达共同终点的那一条被排除：终点识别把两张原迭代箭头放到同一支撑上，
    厚交与坍塌壳见证给出两个首用扩张子的共同源内限制，实际首处分歧的
    两个分量因此相等。-/
theoremₛ js_cover_old_root_contradiction_l
    {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top'
      κ K ℓ ℓ' F F' f τ τ' θ O O' Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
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
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem F O) (leftAgree : Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem F' O') (rightAgree : Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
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
  · obtain_dep ⟨_, g, _, gMap, _, _, _, _, _, _, carrierEq, codeEq, codeS, _⟩ := terminal
    obtain ⟨leftLeg, rightLeg, rightRows, common, rightFixed⟩ := legs g leftContinuation gMap
    subst Y' d' S'
    obtain_dep ⟨_, _, _, _, _, agree⟩ := js_cover_comparison_original_extenders_l V source oκ oldModel
      leftModel ty leftLeg rightLeg leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
      sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans leftFixed
      rightFixed below below' tailFixed tailFixed' cover
    obtain_dep ⟨m, v, U, W, hm, hv, rowU, rowW, different⟩ := disagree g gMap
    exact (different (agree m v U W hm hv rowU rowW)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
