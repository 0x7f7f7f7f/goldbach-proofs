import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceComparison

/-! # 旧根比较的原下降与终点

Jensen–Steel 4.8、4.23、5.6。对于带原下降集的两条腿，若有下降，
在背景模型内找最早下降并读取直到它之前的原图。若两腿都无下降，
初等腿保留 Ω 以下全部序数。共同 Jensen 序列上的真初段会把其
序数高度放入较长模型，因而与 4.8 的高度界冲突。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 严格枝区间中的最早原下降。到每个严格较早枝节点仍有原图。 -/
structure Js_cover_first_drop_d (T G D r t q : M.Domain) : Prop where
  source : Rd_entry_d r q T
  reaches_tip : Rd_entry_d q t T
  drop : M.mem q D
  strict : r ≠ q
  least : ∀ i, Rd_entry_d r i T → Rd_entry_d i t T → M.mem i D → q = i ∨ M.mem q i
  earlier_maps : ∀ i, Rd_entry_d r i T → Rd_entry_d i q T → M.mem i q → ∃ f, It_map_d G r i f

private theoremₛ js_cover_drop_or_arrow_l
    {ω a β T Q G E A Degrees N L D r t : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (root : M.mem r a ∨ r = a) (rt : Rd_entry_d r t T)
    (onlyRoot : ∀ i, Rd_entry_d r i T → Rd_entry_d i t T → (M.mem i a ∨ i = a) → i = r) :
    (∃ f, It_map_d G r t f ∧ (∀ i, Rd_entry_d r i T → Rd_entry_d i t T → ¬ M.mem i D)) ∨
      (∃ q, Js_cover_first_drop_d T G D r t q) := by
  have rootClean : ¬ M.mem r D := by
    intro hr
    obtain ⟨rβ, ar⟩ := tree.drop_bound r hr
    rcases root with ra | eq
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((tree.order.ordinal.mem rβ).transitive a ar r ra)
    · subst a
      exact KP.mem_irrefl_d (ZF.modelsKP Z) r ar
  obtainₛ B, read := ⟪i ∈ β | Rd_entry_d(r, i, T) ∧ Rd_entry_d(i, t, T) ∧ i ∈ D⟫
  have inB {i : M.Domain} (ri : Rd_entry_d r i T) (it : Rd_entry_d i t T) (iD : M.mem i D) :
      M.mem i B := (read i).mpr ⟨(tree.order.bound r i ri).2, ri, it, iD⟩
  by_cases nonempty : ∃ i, M.mem i B
  · obtain_dep ⟨q, hq, least⟩ := tree.order.ordinal.least_eq_l Z.1
      (fun i hi => ((read i).mp hi).1) nonempty
    obtain ⟨qβ, rq, qt, qD⟩ := (read q).mp hq
    have oldClean {i : M.Domain} (ri : Rd_entry_d r i T) (it : Rd_entry_d i t T) (iq : M.mem i q) :
        ¬ M.mem i D := by
      intro iD
      rcases least i (inB ri it iD) with eq | qi
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ iq)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) q ((tree.order.ordinal.mem qβ).transitive i iq q qi)
    refine Or.inr ⟨q, rq, qt, qD, fun eq => rootClean (eq.symm ▸ qD),
      fun i ri it iD => least i (inB ri it iD), ?_⟩
    intro i ri iq hi
    have it := tree.order.trans i q t iq qt
    apply maps.available r i ri
    intro j rj ji different blocked
    have jt := tree.order.trans j i t ji it
    rcases blocked with ja | eq | drop
    · exact different (onlyRoot j rj jt (Or.inl ja))
    · exact different (onlyRoot j rj jt (Or.inr eq))
    · have jq : M.mem j q := (tree.order.forward j i ji).elim (fun eq => eq.symm ▸ hi)
        (fun lt => (tree.order.ordinal.mem qβ).transitive i hi j lt)
      exact oldClean rj jt jq drop
  · have clean : ∀ i, Rd_entry_d r i T → Rd_entry_d i t T → ¬ M.mem i D :=
      fun i ri it iD => nonempty ⟨i, inB ri it iD⟩
    obtain_dep ⟨f, rf⟩ := maps.available r t rt (by
      intro i ri it different blocked
      rcases blocked with ia | eq | drop
      · exact different (onlyRoot i ri it (Or.inl ia))
      · exact different (onlyRoot i ri it (Or.inr eq))
      · exact clean i ri it drop)
    exact Or.inl ⟨f, rf, clean⟩

private theoremₛ js_cover_old_root_is_last_on_leg_l
    {a β T Q G E A Degrees N L D r s t : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (as : M.mem a s) (pred : It_pred_d T r s) (st : Rd_entry_d s t T) :
    ∀ i, Rd_entry_d r i T → Rd_entry_d i t T → (M.mem i a ∨ i = a) → i = r := by
  have os := tree.order.ordinal.mem (tree.order.bound s t st).1
  intro i ri it root
  have hi : M.mem i s := root.elim (os.transitive a as i) (fun eq => eq.symm ▸ as)
  have isTree : Rd_entry_d i s T := by
    rcases tree.order.chain i s t it st with isTree | siTree
    · exact isTree
    · rcases tree.order.forward s i siTree with same | si
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ hi)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive i hi s si)).elim
  have ir := ((pred.2 i).mp isTree).resolve_left (fun same => KP.mem_irrefl_d (ZF.modelsKP Z) s (same ▸ hi))
  rcases tree.order.forward r i ri with same | lt
  · exact same.symm
  · rcases tree.order.forward i r ir with same | gt
    · exact same
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((os.mem hi).transitive r lt i gt)).elim

include Z in
private theoremₛ js_cover_height_from_bound_l
    {Ω X : M.Domain} (oΩ : M.IsOrdinal Ω) (trans : M.TransitiveSet X)
    (noΩ : ¬ M.mem Ω X) (ordinals : M.MemberSubset Ω X) : Ra_height_d Ω X := by
  intro x
  refine ⟨fun hx => ⟨ordinals x hx, oΩ.mem hx⟩, ?_⟩
  rintro ⟨hx, ox⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oΩ with eq | lt | gt
  · exact (noΩ (eq ▸ hx)).elim
  · exact lt
  · exact (noΩ (trans x hx Ω gt)).elim

/-- U 是以 z 为根的原树，V 在实际旧根 r 上取得终点。比较的终点
    初段以同一 Jensen 序列、索引界及两边的实际被动序列和主动顶行给出。
    结论找出一条腿上的最早实际下降，或者从两张原图获得完整高度并识别
    两个终点的载体、隶属码和扩张子序列。 -/
theoremₛ js_cover_old_root_terminal_or_first_drop_l
    {ω Ω z β T Q G E A Degrees N L D r t a β' T' Q' G' E' A' Degrees' N' L' D' s t'
      c₀ W R₀ c X R d Y S d' Y' S' J n p η δ Seq Seq' Top Top' : M.Domain}
    (left : Js_phalanx_tables_d Z z β T Q G E A Degrees N L D)
    (right : Js_phalanx_tables_d Z a β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Js_phalanx_actual_maps_d Z ω z T Q G D)
    (rightMaps : Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (emptyRoot : ∀ x, ¬ M.mem x z) (oldRoot : M.mem r a)
    (afterRoots : M.mem a s) (rootApplied : It_pred_d T' r s) (rightBranch : Rd_entry_d s t' T')
    (rootRow : Rd_entry_d z c₀ Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ W R₀)
    (leftLiteral : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (oldRow : Rd_entry_d r c Q) (rightRootRow : Rd_entry_d r c Q')
    (oldModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sameOldSequence : ∃ B, Rd_entry_d r B Seq ∧ Rd_entry_d r B Seq')
    (leftLast : Rd_entry_d t d Q) (leftModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (rightLast : Rd_entry_d t' d' Q') (rightModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (oΩ : M.IsOrdinal Ω) (rootHeight : Ra_height_d Ω W)
    (leftBound : ∀ i b V R, Rd_entry_d i b Q → KPair_d M b V R → ¬ M.mem Ω V)
    (on : M.IsOrdinal n) (op : M.IsOrdinal p) (initial : M.MemberSubset p n)
    (leftLevel : Ja_value_d J n Y) (rightLevel : Ja_value_d J p Y')
    (leftHeight : Ra_height_d η Y) (rightHeight : Ra_height_d δ Y')
    (leftTrace : ∃ B C, Rd_entry_d t B Seq ∧ Rd_entry_d t C Top ∧
      Je_seq_passive_cut_d J η B ∧ Js_stack_top_rows_d J η C)
    (rightTrace : ∃ B C, Rd_entry_d t' B Seq' ∧ Rd_entry_d t' C Top' ∧
      Je_seq_passive_cut_d J δ B ∧ Js_stack_top_rows_d J δ C) :
    (∃ q, Js_cover_first_drop_d T G D z r q) ∨
    (∃ q, Js_cover_first_drop_d T' G' D' r t' q) ∨
    (∃ f g, It_map_d G z r f ∧ It_map_d G' r t' g ∧
      (∀ i, Rd_entry_d z i T → Rd_entry_d i r T → ¬ M.mem i D) ∧
      (∀ i, Rd_entry_d r i T' → Rd_entry_d i t' T' → ¬ M.mem i D') ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c W X f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d' X Y' g ∧
      Ra_height_d Ω X ∧ Ra_height_d Ω Y' ∧ Y' = Y ∧ d' = d ∧ S' = S ∧
      ∃ B₀ B C, Rd_entry_d r B₀ Seq ∧ Rd_entry_d r B₀ Seq' ∧
        Rd_entry_d t B Seq ∧ Rd_entry_d t' B Seq' ∧
        Rd_entry_d t C Top ∧ Rd_entry_d t' C Top') := by
  have zr := left.order.root_l Z emptyRoot r ((left.model_domain r).mpr ⟨c, oldRow⟩)
  have sβ := (right.order.bound s t' rightBranch).1
  have rβ := right.order.ordinal.transitive s sβ r rootApplied.1
  have rs : Rd_entry_d r s T' := (rootApplied.2 r).mpr (Or.inr (right.order.refl r rβ))
  have rt := right.order.trans r s t' rs rightBranch
  rcases js_cover_drop_or_arrow_l Z left leftMaps (Or.inr rfl) zr
      (fun i _ _ root => root.elim (fun h => (emptyRoot i h).elim) id) with leftLeg | drop
  · rcases js_cover_drop_or_arrow_l Z right rightMaps (Or.inl oldRoot) rt
        (js_cover_old_root_is_last_on_leg_l Z right afterRoots rootApplied rightBranch) with rightLeg | drop
    · obtain ⟨f, fMap, fClean⟩ := leftLeg
      obtain ⟨g, gMap, gClean⟩ := rightLeg
      obtain_dep ⟨W₀, R₁, wModel, rootTrans⟩ := leftLiteral z c₀ rootRow
      obtain ⟨rootCarrier, _⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) wModel.1 rootModel.1
      subst W₀
      obtain_dep ⟨X₀, R₂, xModel, oldTrans⟩ := leftLiteral r c oldRow
      obtain ⟨oldCarrier, _⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) xModel.1 oldModel.1
      subst X₀
      have leftTrans := ja_value_trans_l (ZF.models_kpi_l Z) leftLevel
      have rightTrans := ja_value_trans_l (ZF.models_kpi_l Z) rightLevel
      have fTyped := leftMaps.typed z r f c₀ W R₀ c X R fMap rootRow oldRow rootModel.1 oldModel.1
      have gTyped := rightMaps.typed r t' g c X R d' Y' S' gMap rightRootRow rightLast oldModel.1 rightModel.1
      have oldLow : M.MemberSubset Ω X := fun i hi =>
        fTyped.ordinal_mem_l Z leftMaps.omega rootTrans oldTrans rootModel oldModel ((rootHeight i).mp hi).1 (oΩ.mem hi)
      have rightLow : M.MemberSubset Ω Y' := fun i hi =>
        gTyped.ordinal_mem_l Z rightMaps.omega oldTrans rightTrans oldModel rightModel (oldLow i hi) (oΩ.mem hi)
      have noΩ := leftBound t d Y S leftLast leftModel.1.1
      have indexEq : p = n := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) op on with eq | lt | gt
        · exact eq
        · have proper := ja_value_mem_l (ZF.models_kpi_l Z) lt rightLevel leftLevel
          obtain_dep ⟨height, heightMem, readHeight⟩ := ja_ordinal_part_l Z on leftLevel proper
          have sameHeight := Z.1.eq_of_same_members height δ
            (fun x => (readHeight x).trans (rightHeight x).symm)
          have δY : M.mem δ Y := sameHeight ▸ heightMem
          have bound : M.MemberSubset Ω δ := fun i hi =>
            (rightHeight i).mpr ⟨rightLow i hi, oΩ.mem hi⟩
          obtain_dep ⟨δ₀, oδ₀, cut⟩ := KP.ordinal_part_l (ZF.modelsKP Z) rightTrans
          have oδ : M.IsOrdinal δ :=
            (Z.1.eq_of_same_members δ₀ δ fun i => (cut i).trans (rightHeight i).symm) ▸ oδ₀
          exact (noΩ (KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP Z) oΩ oδ bound leftTrans δY)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (initial n gt)).elim
      have rightAtIndex : Ja_value_d J n Y' := indexEq ▸ rightLevel
      have carrierEq := ja_value_unique_l (ZF.models_kpi_l Z) rightAtIndex leftLevel
      have rightAtCarrier : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y S' := carrierEq ▸ rightModel
      have codeEq := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 rightAtCarrier leftModel
      have heightEq : δ = η := by
        have h : Ra_height_d δ Y := carrierEq ▸ rightHeight
        exact Z.1.eq_of_same_members δ η fun i => (h i).trans (leftHeight i).symm
      obtain_dep ⟨B, C, seq, top, passive, active⟩ := leftTrace
      obtain_dep ⟨B', C', seq', top', passive', active'⟩ := rightTrace
      have passiveAt : Je_seq_passive_cut_d J η B' := heightEq ▸ passive'
      have activeAt : Js_stack_top_rows_d J η C' := heightEq ▸ active'
      have samePassive : B' = B := Z.1.eq_of_same_members B' B fun i =>
        (passiveAt i).trans (passive i).symm
      have sameActive : C' = C := Z.1.eq_of_same_members C' C fun i =>
        (activeAt i).trans (active i).symm
      obtain_dep ⟨B₀, oldSeq, oldSeq'⟩ := sameOldSequence
      exact Or.inr (Or.inr ⟨f, g, fMap, gMap, fClean, gClean, fTyped, gTyped,
        js_cover_height_from_bound_l Z oΩ oldTrans (leftBound r c X R oldRow oldModel.1.1) oldLow,
        js_cover_height_from_bound_l Z oΩ rightTrans (fun h => noΩ (carrierEq ▸ h)) rightLow,
        carrierEq, codeEq.1, codeEq.2, B₀, B, C, oldSeq, oldSeq', seq, samePassive ▸ seq', top, sameActive ▸ top'⟩)
    · exact Or.inr (Or.inl drop)
  · exact Or.inl drop

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
