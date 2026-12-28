import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterBounds
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosure
import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootMasterCodeSection.CoverCountablePositiveRootReductBounds

theorem Conjectures.YesMetaSetTheory.JensenSteelPositiveRootMasterCodeSection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω A α c C R ρ p β Y Q d S ξ D A' C' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C) (sourceModel : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (stage : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d Kp ω A α c C ρ p β Y Q d S)
    (masterClosed : YesMetaZFC.SetTheory.InnerModel.Ra_closed_d Q Y)
    (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c C ρ)
    (pC : M.mem p C) (generated : YesMetaZFC.SetTheory.InnerModel.Ra_r1_gen_d Kp ω c C ρ p)
    (targetClosed : YesMetaZFC.SetTheory.InnerModel.Ra_closed_d A' Y)
    (targetInitial : M.MemberSubset Y C')
    (lt : M.mem ξ ρ)
    (hD : YesMetaZFC.SetTheory.InnerModel.Ra_s1_subset_d I ω c C ξ D),
    ∃ W t T E Vslice,
      M.mem W Y ∧ M.mem W C' ∧ M.mem t Y ∧ M.mem T Y ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_fun_d .pair t t t T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_fun_d .prod ξ T ξ W ∧
      M.mem E Y ∧ M.mem E C' ∧ M.mem D Y ∧ M.mem D C' ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_cut_d Q W E ∧ YesMetaZFC.SetTheory.InnerModel.Rd_fun_d .fiber E t E D ∧
      M.mem Vslice Y ∧ M.mem Vslice C' ∧
      M.MemberSubset Vslice D ∧
      (∀ y, M.mem y Vslice ↔ M.mem y D ∧ M.mem y A') := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Ra_r1_d.cover_positive_master_slice_l
