import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelCopyGeneratorImageReflection.CoverCountableCopyGeneratorTransport

theorem Conjectures.YesMetaSetTheory.JensenSteelCopyGeneratorImageReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ κ' ell ell' X R Y S O O' V V' P P' Rₚ Rₚ'
      c c' b b' q q' σ π j j' k η η' : M.Domain}
    (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hO : M.TransitiveSet O)
    (hP : M.TransitiveSet P) (hP' : M.TransitiveSet P')
    (mSource : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (mTarget : YesMetaZFC.SetTheory.Internal.Smem_d I c' Y S)
    (mOwner : YesMetaZFC.SetTheory.Internal.Smem_d I b O V) (mOwner' : YesMetaZFC.SetTheory.Internal.Smem_d I b' O' V')
    (mdl : YesMetaZFC.SetTheory.Internal.Smem_d I q P Rₚ) (mdl' : YesMetaZFC.SetTheory.Internal.Smem_d I q' P' Rₚ')
    (hπ : YesMetaZFC.SetTheory.Internal.Smap_d I ω c c' X Y π)
    (hj' : YesMetaZFC.SetTheory.Internal.Smap_d I ω c' q' Y P' j')
    (hk : YesMetaZFC.SetTheory.Internal.Smap_d I ω q q' P P' k)
    (hσ : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' O O' σ)
    (hκπ : Row κ κ' π)
    (hκσ : Row κ κ' σ)
    (hLσ : Row ell ell' σ)
    (hLk : Row ell ell' k)
    (hκ : M.IsOrdinal κ) (hell : M.IsOrdinal ell)
    (commute : ∀ x x' y y', Row x x' π → Row x y j →
      Row x' y' j' → Row y y' k)
    (fixed : ∀ a a', M.mem a ell → Row a a' σ → Row a a' k)
    (hηη' : Row η η' k)
    (gen' : YesMetaZFC.SetTheory.InnerModel.Je_generator_d κ' Y ell' j' η'),
    YesMetaZFC.SetTheory.InnerModel.Je_generator_d κ X ell j η ∧ Row η η' σ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_generator_image_reflection_l
