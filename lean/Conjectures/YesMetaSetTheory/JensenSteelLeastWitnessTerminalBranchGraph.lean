import Conjectures.YesMetaSetTheory.JensenSteelTerminalPrefixBranchUniqueness.CoverLeastWitnessTerminalBranches
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import Conjectures.YesMetaSetTheory.JensenSteelLeastWitnessTerminalBranchGraph.CoverLeastWitnessTerminalBranchGraph

theorem Conjectures.YesMetaSetTheory.JensenSteelLeastWitnessTerminalBranchGraph :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω a s F W : M.Domain} {u : Fin 11 → M.Domain}
    (source : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_family_d Z ω a s F W u)
    (tips : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {i j : M.Domain},
      Row n r F → Row m t F → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r → YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d w t →
      M.SuccessorOf (v 0) i → M.SuccessorOf (w 0) j →
      M.MemberSubset (v 0) (w 0) → Row i j (u 1)),
    ∃ U b, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prefix_union_d F s U ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a s U ∧ YesMetaZFC.SetTheory.LargeCardinal.It_branch_d s (U 1) b := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_family_d.certified_terminal_branch_union_l
