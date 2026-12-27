import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorHeight
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonAgreement

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap :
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
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let rows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  ∀ {ω κ K X R c Y S d f g L L' E E' t t' n D Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : coded c X R) (my : coded d Y S) (ty : M.TransitiveSet Y)
    (left : leg ω κ X c Y d f L E t) (right : leg ω κ X c Y d g L' E' t')
    (hn : M.mem n ω) (hd : space κ n D)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : rows ω X Y labels eval targetEval f) (rightRows : rows ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, entry x y f) ∧ (∃ x, entry x y g))
    (lowerTrans : M.TransitiveSet C) (domainLower : M.MemberSubset D C)
    (leftFixed : ∀ x, M.mem x C → entry x x f) (rightFixed : ∀ x, M.mem x C → entry x x g)
    (cover : ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ entry x y f) →
      hull ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ YesMetaZFC.SetTheory.Mc_iso_d H N F ∧
        ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N),
    ∀ a U U', fn n L a → fn n L' a → (∀ i k x, entry i x a → entry k x a → i = k) →
      entry a U E → entry a U' E' → entry a a t → entry a a t' →
      ∀ B, M.mem B X → M.MemberSubset B D → (M.mem B U ↔ M.mem B U') := by
  intro M V
  dsimp only
  intro ω κ K X R c Y S d f g L L' E E' t t' n D Γ C labels keys eval tuples targetKeys targetEval
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_component_agree_l V
