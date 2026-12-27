import Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer.PhalanxCoverLimitLayer
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixOrder
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixCertify

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let tuple := YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d (M := M) (n := 10)
  let tree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let maps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let clean := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d (M := M)
  let mark := fun (F i x : M.Domain) => ∃ A, entry i A F ∧ M.mem x A
  let row := fun (ω a s : M.Domain) (v : Fin 11 → M.Domain) =>
    M.MemberSubset (v 0) s ∧
    tree a (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) ∧
    maps ω a (v 1) (v 2) (v 3) (v 9) ∧
    (∀ r f, entry r f (v 3) → ∃ i j, YesMetaZFC.SetTheory.KPair_d M r i j) ∧
    (∀ i c, entry i c (v 2) → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c) ∧
    M.IsSequenceOfLength I (v 10) (v 0)
  let cut := fun (v w : Fin 11 → M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d
      (v 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9)
      (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) ∧
    (∀ i A, entry i A (v 10) ↔ M.mem i (v 0) ∧ entry i A (w 10))
  let unionData := fun (F s : M.Domain) (U : Fin 11 → M.Domain) =>
    U 0 = s ∧
    (∀ h x, M.mem x (U h) ↔ YesMetaZFC.SetTheory.LargeCardinal.Tg_run_value_d h F x) ∧
    (∀ {n r} {v : Fin 11 → M.Domain}, entry n r F → tuple v r → cut v U)
  ∀ {ω a s F : M.Domain} (ordinal : M.IsOrdinal s) (root : M.mem a s)
      (rows : ∀ n r, entry n r F → ∃ v : Fin 11 → M.Domain, tuple v r ∧ row ω a s v)
      (covers : ∀ i, M.mem i s → ∃ n r, ∃ v : Fin 11 → M.Domain,
        entry n r F ∧ tuple v r ∧ M.mem i (v 0))
      (aligns : ∀ {n r m t} {v w : Fin 11 → M.Domain},
        entry n r F → entry m t F → tuple v r → tuple w t →
        M.MemberSubset (v 0) (w 0) → cut v w),
    (∃ U : Fin 11 → M.Domain, unionData F s U ∧ row ω a s U) ∧
    (∀ {b Δ Ebar τ V : M.Domain} {U : Fin 11 → M.Domain}
        (un : unionData F s U) (k : M.Domain)
        (limit : M.IsLimitOrdinal s)
        (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s (U 1) b)
        (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
        (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
        (wellFounded : ∀ B J X p H R q C W,
          (∀ i, M.mem i B ↔ clean a b (U 1) (U 9) i) →
          (∀ i j, entry i j J ↔ M.mem i B ∧ M.mem j B ∧ entry i j (U 1)) →
          YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J (U 2) (U 3) X p H R →
          YesMetaZFC.SetTheory.Internal.Di_limit_d X p H R q C W →
          YesMetaZFC.SetTheory.Internal.Di_classes_d X H q → YesMetaZFC.SetTheory.Wf_rel_d C W)
        (oldCoherent : ∀ {n r i j f x y : M.Domain} {v : Fin 11 → M.Domain},
          entry n r F → tuple v r → clean a b (U 1) (U 9) i → clean a b (U 1) (U 9) j →
          (YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)) (v 3) i j f → entry x y f → (mark (v 10) i x ↔ mark (v 10) j y))
        (oτ : M.IsOrdinal τ) (reflected : YesMetaZFC.SetTheory.InnerModel.Ja_value_d Ebar τ V)
        (anchors : ∀ x, M.mem x V → ∃ i A, clean a b (U 1) (U 9) i ∧
          M.mem x A ∧ M.TransitiveSet A ∧ (∀ y, M.mem y A → (mark (U 10) i y ↔ M.mem y Ebar)) ∧
          (∀ j f, clean a b (U 1) (U 9) j → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)) (U 3) i j f →
            ∀ y, M.mem y A → entry y y f)),
      ∃ β T' Q' G' Degree' F' d Y S A C,
        M.SuccessorOf β s ∧ tree a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
        maps ω a T' Q' G' (U 9) ∧ YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T' Q' G' s ∧
        M.IsSequenceOfLength I F' β ∧
        (∀ i c, entry i c Q' ↔ entry i c (U 2) ∨ i = s ∧ c = d) ∧
        (∀ i B, entry i B F' ↔ entry i B (U 10) ∨ i = s ∧ B = A) ∧
        (∀ i f x y, M.mem i s → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)) G' i s f → entry x y f → (mark (U 10) i x ↔ M.mem y A)) ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d A τ V ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V C ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d Ebar V C) := by
  intro M Z
  dsimp only
  intro wOmega a s F os root rows covers aligns
  have family : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_family_d Z wOmega a s F := by
    refine ⟨os, root, ?_, covers, ?_⟩
    · intro n r nr
      obtain ⟨v, packed, bounded, tree, maps, keys, literal, predicates⟩ := rows n r nr
      exact ⟨v, packed, ⟨bounded, tree, maps, keys, literal, predicates⟩⟩
    · intro n r m t v w nr mt cv cw length
      exact ⟨(aligns nr mt cv cw length).1, (aligns nr mt cv cw length).2⟩
  constructor
  · obtain ⟨U, un, row⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_family_d.certified_union_l Z family
    refine ⟨U, ⟨un.length, un.member, ?_⟩,
      ⟨row.bounded, row.tree, row.maps, row.map_keys, row.literal, row.predicates⟩⟩
    intro n r v nr packed
    have restricted := un.restriction nr packed
    exact ⟨restricted.tables, restricted.predicates⟩
  · intro b drops Ebar tau V U un k limit branch finite readDrop wf coherent oTau reflected anchors
    have data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_union_d F s U := by
      refine ⟨un.1, un.2.1, ?_⟩
      intro n r v nr packed
      have restricted := un.2.2 nr packed
      exact ⟨restricted.1, restricted.2⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_union_d.extend_limit_l
      Z data family k limit branch finite readDrop wf coherent oTau reflected anchors
