import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import Conjectures.YesMetaSetTheory.JensenSteelCofinalBranchUnion.CoverLeastWitnessCofinalBranch

theorem Conjectures.YesMetaSetTheory.JensenSteelCofinalBranchUnion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (family : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_family_d Z ω a s F W u)
    (total : ∀ n r, Row n r F → ∃ β, Row r β B)
    (records : ∀ r β, Row r β B → ∃ n, ∃ v : Fin 11 → M.Domain,
    Row n r F ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r)
    (branch : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {β : M.Domain},
    Row n r F → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r → Row r β B →
    YesMetaZFC.SetTheory.LargeCardinal.It_branch_d (v 0) (v 1) β)
    (coherent : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {β γ : M.Domain},
    Row n r F → Row m t F →
    YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d w t →
    Row r β B → Row t γ B →
    M.MemberSubset (v 0) (w 0) → M.MemberSubset β γ),
    ∃ U b, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_union_d F s U ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a s U ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s (U 1) b := by
  intro M Z Kp I Row ω a s F B W u family total records branch coherent
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_source_d.certified_branch_l Z ⟨family, total, records, branch, coherent⟩
