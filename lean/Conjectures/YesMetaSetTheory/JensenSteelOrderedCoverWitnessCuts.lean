import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {u v w : Fin 11 → M.Domain}
    (vu : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d v u)
    (wu : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d w u)
    (sub : M.MemberSubset (v 0) (w 0)),
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d v w := by
  intro M _
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d.of_ordered_cuts_l M
