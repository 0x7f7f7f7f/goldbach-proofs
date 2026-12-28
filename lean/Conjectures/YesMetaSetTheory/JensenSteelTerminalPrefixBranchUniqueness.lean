import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import Conjectures.YesMetaSetTheory.JensenSteelTerminalPrefixBranchUniqueness.CoverLeastWitnessTerminalBranches

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalPrefixBranchUniqueness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω a s W κ : M.Domain} {u v : Fin 11 → M.Domain}
    (cut : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_d Z ω a s W κ u v)
    {i : M.Domain} (last : M.SuccessorOf (v 0) i),
    ∃ b, YesMetaZFC.SetTheory.LargeCardinal.It_branch_d (v 0) (v 1) b ∧
      (∀ x, M.mem x b ↔ M.mem x s ∧ Row x i (u 1)) ∧
      (∀ c, YesMetaZFC.SetTheory.LargeCardinal.It_branch_d (v 0) (v 1) c → c = b) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_cut_d.terminal_branch_l
