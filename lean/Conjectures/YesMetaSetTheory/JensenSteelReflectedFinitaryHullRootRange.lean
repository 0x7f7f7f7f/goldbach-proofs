import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelReflectedFinitaryHullRootRange.LocalCoreReflectionHullRange

theorem Conjectures.YesMetaSetTheory.JensenSteelReflectedFinitaryHullRootRange :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω W Y f T D F K D' K' A B H J : M.Domain}
    (arrow : M.IsSetInjectionFromTo I f W Y)
    (sourceGraph : M.IsSetFunctionFromTo I K D W)
    (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω W F)
    (tableDomain : M.IsCartesianProduct I D T F)
    (rows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω W Y T K K' f)
    (seedImage : YesMetaZFC.SetTheory.Ev_image_d I f A B)
    (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω W T K A H)
    (targetHull : YesMetaZFC.SetTheory.Fc_hull_d I ω Y T K' B J),
    ∀ value, M.mem value J → ∃ preimage, Row preimage value f := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_finitary_hull_root_range_l
