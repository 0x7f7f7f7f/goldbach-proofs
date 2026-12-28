import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit.SpecialPhalanxCopyActualLimit
import Conjectures.YesMetaSetTheory.JensenSteelCopyLimitBadBranch.CoverCountableCopyBadBranch

theorem Conjectures.YesMetaSetTheory.JensenSteelCopyLimitBadBranch :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω a s T Q G E Applied Degree N L D
      α' T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s)
    (finiteDrops : ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T' ∧ M.mem i D)
    (literal : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (upperTree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α' T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (hs : M.mem s α')
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_successor_d T T' D D' j)
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j δ T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j δ T' ∧ (i = j ∨ M.mem i j))
    (upperCofinal : ∀ i, M.mem i s →
      ∃ j, M.mem j s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j s T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T' Q' G' s)
    (upperLiteral : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q' → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s d' Q') (target : YesMetaZFC.SetTheory.Internal.Smem_d I d' Y' S')
    (copy : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_copy_rows_d Z ω s Q G Q' G' F),
    ∃ b B' P' B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i b ↔ M.mem i s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T') ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b ∧
      (∀ i, M.mem i B' ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d a b T' D' i) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B' Q' G' d' Y' S' P' ∧
      (∀ i f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P' ↔ M.mem i s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i s f) ∧
      (∀ i, M.mem i B ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_limit_index_d a b T D i) ∧
      M.MemberSubset B B' ∧
      (∀ i k, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i k J ↔ M.mem i B ∧ M.mem k B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i k T) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G A p H R ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R q C V ∧ YesMetaZFC.SetTheory.Internal.Di_classes_d A H q ∧
      YesMetaZFC.SetTheory.Wf_rel_d C V ∧ YesMetaZFC.SetTheory.Wc_graph_d C V e ∧ M.IsSetBijectionFromTo I e C Y ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d Y S ∧ M.TransitiveSet Y ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A p H R r Y S ∧ YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω B Q G d Y S P ∧
      (∀ t y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t z q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z y e) ∧
      (∀ i f, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P ↔ M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f) ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i f P → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i u F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v P' →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' u → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' v → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' j := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_copy_bad_branch_l
