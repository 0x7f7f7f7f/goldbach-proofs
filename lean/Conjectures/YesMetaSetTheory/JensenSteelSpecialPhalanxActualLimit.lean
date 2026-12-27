import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimit
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit.SpecialPhalanxCopyOrder
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit.SpecialPhalanxCopyLimitCone
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit.SpecialPhalanxCopyActualLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let actualMaps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let clean := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let cone := YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I
  ∀ {ω a s T Q G E Applied Degree N L D b Δ
      α' T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (tree : tables a s T Q G E Applied Degree N L D)
    (maps : actualMaps ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b)
    (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (upperTree : tables a α' T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : actualMaps ω a T' Q' G' D')
    (hs : M.mem s α')
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      (∃ k, pred T k j ∧ pred T' k j) ∧ (M.mem j D' → M.mem j D))
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ entry j δ T ∧ entry j δ T' ∧ (i = j ∨ M.mem i j))
    (selected : ∀ i, M.mem i s →
      ∃ j, M.mem j b ∧ entry j s T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T' Q' G' s)
    (upperLiteral : ∀ i c, entry i c Q' → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (row : entry s d' Q') (target : membership d' Y' S')
    (copy : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω b Q G Q' G' F),
    ∃ B' P' B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i B' ↔ clean a b T' D' i) ∧
      cone ω B' Q' G' d' Y' S' P' ∧
      (∀ i f, entry i f P' ↔ M.mem i s ∧ iterMap G' i s f) ∧
      (∀ i, M.mem i B ↔ clean a b T D i) ∧ M.MemberSubset B B' ∧
      (∀ i k, entry i k J ↔ M.mem i B ∧ M.mem k B ∧ entry i k T) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G A p H R ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R q C V ∧
      YesMetaZFC.SetTheory.Internal.Di_classes_d A H q ∧
      YesMetaZFC.SetTheory.Wf_rel_d C V ∧ YesMetaZFC.SetTheory.Wc_graph_d C V e ∧
      M.IsSetBijectionFromTo I e C Y ∧ membership d Y S ∧ M.TransitiveSet Y ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R r Y S ∧ cone ω B Q G d Y S P ∧
      (∀ t y, entry t y r ↔ M.mem t A ∧ ∃ z, entry t z q ∧ entry z y e) ∧
      (∀ i f, entry i f P ↔ M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f) ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', entry i f P → entry i u F → entry i v P' →
        entry x y f → entry x x' u → entry x' y' v → entry y y' j := by
  intro M Z
  dsimp only
  intro ω a s T Q G E Applied Degree N L D b Δ α' T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S'
  intro tree maps limit branch finite readDrop literal upperTree upperMaps hs steps limits selected
  intro dropSteps coverage upperLiteral row target copy
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_actual_limit_l Z
    tree maps limit branch finite readDrop literal upperTree upperMaps hs
    (fun i j hj ha successor =>
      ⟨(steps i j hj ha successor).1, (steps i j hj ha successor).2⟩)
    limits selected dropSteps coverage upperLiteral row target copy
