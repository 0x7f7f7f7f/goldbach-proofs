import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import Conjectures.YesMetaSetTheory.JensenSteelComparisonMeasureReadback.CoverComparisonComponent

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonMeasureReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let coded := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let leg := fun (ω κ X c Y d j L E t : M.Domain) =>
    ∃ c₀ Y₀ S₀ e,
      M.IsOrdinal L ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X E ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X E ∧ YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ L E ∧
      YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ L X E ∧ coded c₀ Y₀ S₀ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L E c c₀ e ∧ embedding ω c₀ d Y₀ Y t ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_comp_d e t j
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let space := YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d (M := M)
  ∀ {ω κ X R c Y d j L E t : M.Domain} (mx : coded c X R)
      (hf : leg ω κ X c Y d j L E t),
    embedding ω c d X Y j ∧
      ∀ {K S n D a U B B' D' : M.Domain}
        (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
        (oκ : M.IsOrdinal κ) (my : coded d Y S) (hn : M.mem n ω)
        (hd : space κ n D) (ha : fn n L a)
        (inj : ∀ i k x, entry i x a → entry k x a → i = k)
        (row : entry a U E) (fixed : entry a a t) (sub : M.MemberSubset B D)
        (image : entry B B' j) (spaceImage : entry D D' j),
        M.mem a D' ∧ (M.mem B U ↔ M.mem a B') := by
  intro M V
  dsimp only
  intro ω κ X R c Y d j L E t mx hf
  refine ⟨YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d.elementary_l V mx hf, ?_⟩
  intro K S n D a U B B' D' source oκ my hn hd ha inj row fixed sub image spaceImage
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d.read_l V source oκ mx my hf hn hd ha inj row fixed sub image spaceImage
