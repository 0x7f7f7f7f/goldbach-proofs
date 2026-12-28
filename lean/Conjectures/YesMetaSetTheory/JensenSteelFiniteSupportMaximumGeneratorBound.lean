import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.JensenSteelFiniteSupportMaximumGeneratorBound.CoverCountableCopyFiniteSupportBound

theorem Conjectures.YesMetaSetTheory.JensenSteelFiniteSupportMaximumGeneratorBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Maximum := fun L a n ξ : M.Domain =>
      M.IsOrdinal ξ ∧ M.mem ξ L ∧
  (∃ i, M.mem i n ∧ Row i ξ a) ∧
  ∀ i v, M.mem i n → Row i v a → v = ξ ∨ M.mem v ξ
  ∀ {ω κ L X R F J O Z₀ A p T S q C W j a f η θ : M.Domain}
    (hw : M.IsOmega ω) (hL : M.IsOrdinal L) (hθ : M.IsOrdinal θ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O Z₀ A p T S)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T S q C W)
    (repr : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f η) (nonempty : ∃ i v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v a)
    (gen : YesMetaZFC.SetTheory.InnerModel.Je_generator_d κ X L j η)
    (coordinates : ∀ i v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v a → M.mem v θ)
    (image : ∀ n ξ, Maximum L a n ξ →
      M.mem ξ η → YesMetaZFC.SetTheory.InnerModel.Je_ordinal_image_d κ X j ξ η),
    M.mem η θ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_generator_bound_of_nonempty_support_l
