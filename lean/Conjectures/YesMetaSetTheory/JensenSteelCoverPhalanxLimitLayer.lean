import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitCanonicalQuotient
import Conjectures.YesMetaSetTheory.JensenSteelStackSigma1Reflection.StackProjection
import Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer.PhalanxCoverLimitLayer

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let actualMaps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let cleanIndex (a b T D i : M.Domain) : Prop :=
    M.mem i b ∧ ∀ r, M.mem r b → entry i r T →
      r ≠ i → ¬ (M.mem r a ∨ r = a ∨ M.mem r D)
  let mark (F i x : M.Domain) : Prop := ∃ A, entry i A F ∧ M.mem x A
  ∀ {ω a s T Q G E Applied Degree N L D b Δ F Ebar τ V : M.Domain}
      (k : M.Domain)
      (tree : tables a s T Q G E Applied Degree N L D)
      (maps : actualMaps ω a T Q G D)
      (limit : M.IsLimitOrdinal s) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b)
      (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
      (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
      (wellFounded : ∀ B J U p H R q C W,
        (∀ i, M.mem i B ↔ cleanIndex a b T D i) →
        (∀ i j, entry i j J ↔ M.mem i B ∧ M.mem j B ∧ entry i j T) →
        YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G U p H R → YesMetaZFC.SetTheory.Internal.Di_limit_d U p H R q C W → YesMetaZFC.SetTheory.Internal.Di_classes_d U H q → YesMetaZFC.SetTheory.Wf_rel_d C W)
      (predicates : M.IsSequenceOfLength I F s)
      (coherent : ∀ {i j f x y}, cleanIndex a b T D i → cleanIndex a b T D j →
        iterMap G i j f → entry x y f → (mark F i x ↔ mark F j y))
      (oτ : M.IsOrdinal τ) (reflected : YesMetaZFC.SetTheory.InnerModel.Ja_value_d Ebar τ V)
      (anchors : ∀ x, M.mem x V → ∃ i U, cleanIndex a b T D i ∧ M.mem x U ∧ M.TransitiveSet U ∧
        (∀ y, M.mem y U → (mark F i y ↔ M.mem y Ebar)) ∧
        (∀ j f, cleanIndex a b T D j → iterMap G i j f →
          ∀ y, M.mem y U → entry y y f)),
      ∃ β T' Q' G' Degree' F' d Y S A C,
        M.SuccessorOf β s ∧ tables a β T' Q' G' E Applied Degree' N L D ∧
        actualMaps ω a T' Q' G' D ∧ YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T' Q' G' s ∧
        M.IsSequenceOfLength I F' β ∧
        (∀ i c, entry i c Q' ↔ entry i c Q ∨ i = s ∧ c = d) ∧
        (∀ i B, entry i B F' ↔ entry i B F ∨ i = s ∧ B = A) ∧
        (∀ i f x y, M.mem i s → iterMap G' i s f → entry x y f →
          (mark F i x ↔ M.mem y A)) ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d A τ V ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A V C ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d Ebar V C := by
  intro M Z
  dsimp only
  intro ω a s T Q G E Applied Degree N L D b Δ F Ebar τ V
  intro k tree maps limit branch finite readDrop literal wellFounded
  intro predicates coherent oτ reflected anchors
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_cover_extend_limit_l Z
    k tree maps limit branch finite readDrop literal wellFounded
    predicates coherent oτ reflected anchors
