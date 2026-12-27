import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranchSystem
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitFactor
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitProjection
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let model := YesMetaZFC.SetTheory.Internal.Smdl_d I
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let cone := YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I
  let clean := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d (M := M)
  let copyRows (ω b Q G Q' G' F : M.Domain) : Prop :=
    M.IsSetFunction I F ∧
      (∀ i, M.mem i b → ∃ u, entry i u F) ∧
      (∀ i u c X R d Y S, entry i u F → entry i c Q → entry i d Q' →
        model c X R → model d Y S → elementary ω c d X Y u) ∧
      (∀ i k f, M.mem i b → M.mem k b → iterMap G i k f →
        ∃ g, iterMap G' i k g ∧ ∀ u v, entry i u F → entry k v F →
          ∀ x x' y y', entry x x' u → entry x y f → entry y y' v → entry x' y' g)
  ∀ {ω a s T Q G E Applied Degree N L D b Δ B' Q' G' F d' Y' S' P' : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b)
    (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (copy : copyRows ω b Q G Q' G' F)
    (live : ∀ i, clean a b T D i → M.mem i B')
    (upperRows : ∀ i, M.mem i B' → ∃ c X R, entry i c Q' ∧ model c X R)
    (target : membership d' Y' S') (upper : cone ω B' Q' G' d' Y' S' P'),
    ∃ B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i B ↔ clean a b T D i) ∧
      (∀ i k, entry i k J ↔ M.mem i B ∧ M.mem k B ∧ entry i k T) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G A p H R ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R q C V ∧
      YesMetaZFC.SetTheory.Internal.Di_classes_d A H q ∧
      YesMetaZFC.SetTheory.Wf_rel_d C V ∧ YesMetaZFC.SetTheory.Wc_graph_d C V e ∧
      M.IsSetBijectionFromTo I e C Y ∧ membership d Y S ∧ M.TransitiveSet Y ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R r Y S ∧ cone ω B Q G d Y S P ∧
      (∀ t y, entry t y r ↔ M.mem t A ∧ ∃ z, entry t z q ∧ entry z y e) ∧
      (∀ i f, entry i f P ↔ M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f) ∧
      elementary ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', entry i f P → entry i u F → entry i v P' →
        entry x y f → entry x x' u → entry x' y' v → entry y y' j := by
  intro M Z
  dsimp only
  intro ω a s T Q G E Applied Degree N L D b Δ B' Q' G' F d' Y' S' P'
  intro tree maps limit branch finite readDrop literal copy live upperRows target upper
  obtain ⟨function, total, typed, square⟩ := copy
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_special_copy_limit_l Z
    tree maps limit branch finite readDrop literal ⟨function, total, typed, square⟩
    live upperRows target upper
