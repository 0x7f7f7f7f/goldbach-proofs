import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators
import Conjectures.YesMetaSetTheory.JensenSteelActualRepresentativeGeneratorBound.CoverCountableCopyUnseenGeneratorBounds

theorem Conjectures.YesMetaSetTheory.JensenSteelActualRepresentativeGeneratorBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {κ X lam j η ξ θ : M.Domain}
    (hlam : M.IsOrdinal lam) (hθ : M.IsOrdinal θ)
    (gen : YesMetaZFC.SetTheory.InnerModel.Je_generator_d κ X lam j η)
    (hξlam : M.mem ξ lam)
    (repr : YesMetaZFC.SetTheory.InnerModel.Je_ordinal_image_d κ X j ξ η)
    (hξθ : M.mem ξ θ),
    M.mem η θ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_generator_bound_of_actual_representative_l
