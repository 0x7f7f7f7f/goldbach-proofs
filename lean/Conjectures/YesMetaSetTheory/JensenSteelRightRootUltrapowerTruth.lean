import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.JensenSteelRightRootUltrapowerTruth.CoverCountableRootFactorTruth

theorem Conjectures.YesMetaSetTheory.JensenSteelRightRootUltrapowerTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c d e X Y R W S j k ψ κ L F : M.Domain}
    (right : YesMetaZFC.SetTheory.InnerModel.Fn0_d X Y j)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I d Y R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I e W S)
    (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F d e k)
    (collapse : YesMetaZFC.SetTheory.Internal.Smap_d I ω c e X W ψ)
    (square : ∀ x y z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y z k → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x z ψ),
    YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y j := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_right_root_ultrapower_full_l
