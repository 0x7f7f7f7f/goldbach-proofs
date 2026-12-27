import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitCanonicalQuotient
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranchSystem
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxConstructedLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitMergedTables
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitMergedMaps
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitTableMerge

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let iterMap := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let actualMaps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let cleanIndex (a b T D i : M.Domain) : Prop :=
    M.mem i b ∧ ∀ r, M.mem r b → entry i r T →
      r ≠ i → ¬ (M.mem r a ∨ r = a ∨ M.mem r D)
  ∀ {ω Ω a s T Q G E Applied Degree N L D b Δ : M.Domain}
      (k : M.Domain) (tree : tables a s T Q G E Applied Degree N L D)
      (maps : actualMaps ω a T Q G D)
      (limit : M.IsLimitOrdinal s) (branch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s T b)
      (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
      (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
      (wellFounded : ∀ B J U p H R q C V,
        (∀ i, M.mem i B ↔ cleanIndex a b T D i) →
        (∀ i j, entry i j J ↔ M.mem i B ∧ M.mem j B ∧ entry i j T) →
        YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G U p H R → YesMetaZFC.SetTheory.Internal.Di_limit_d U p H R q C V → YesMetaZFC.SetTheory.Internal.Di_classes_d U H q → YesMetaZFC.SetTheory.Wf_rel_d C V)
      (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (short : M.mem s Ω)
      (dropSteps : ∀ i, M.mem i D → ∃ j, M.SuccessorOf i j)
      (earlier : ∀ i c X R, M.mem i s → entry i c Q → YesMetaZFC.SetTheory.KPair_d M c X R → ¬ M.mem Ω X),
      ∃ β U Q' G' Degree' d Y S,
        M.SuccessorOf β s ∧ tables a β U Q' G' E Applied Degree' N L D ∧
        actualMaps ω a U Q' G' D ∧ YesMetaZFC.SetTheory.LargeCardinal.It_limit_d U Q' G' s ∧
        (∀ i j, entry i j U ↔ entry i j T ∨ j = s ∧ (i = s ∨ M.mem i b)) ∧
        (∀ i c, entry i c Q' ↔ entry i c Q ∨ i = s ∧ c = d) ∧
        (∀ i t, entry i t Degree' ↔ entry i t Degree ∨ i = s ∧ t = k) ∧
        (∀ i j f, M.mem j s → (iterMap G' i j f ↔ iterMap G i j f)) ∧
        entry s d Q' ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d Y S ∧ M.TransitiveSet Y ∧ (¬ M.mem Ω Y) ∧
        ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
          ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  intro M ZC
  dsimp only
  intro ω Ω a s T Q G E Applied Degree N L D b Δ
  intro k tree maps limit branch finite readDrop literal wellFounded
  intro wΩ regular short dropSteps earlier
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_extend_limit_height_le_l ZC
    k tree maps limit branch finite readDrop literal wellFounded
    wΩ regular short dropSteps earlier
