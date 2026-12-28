import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSupportRestrictionRepresentative.CoverCountableCopyBoundedSupportRestriction

theorem Conjectures.YesMetaSetTheory.JensenSteelBoundedSupportRestrictionRepresentative :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Maximum := fun L a n ξ : M.Domain =>
      M.IsOrdinal ξ ∧ M.mem ξ L ∧
  (∃ i, M.mem i n ∧ Row i ξ a) ∧
  ∀ i v, M.mem i n → Row i v a → v = ξ ∨ M.mem v ξ
  ∀ {ω κ L B X R F G H
      J O Z₀ A p T S q C W
      J' O' Z' A' p' T' S' q' C' W' a f η : M.Domain}
    (hω : M.IsOmega ω) (hL : M.IsOrdinal L) (hB : M.IsOrdinal B)
    (below : M.MemberSubset B L)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ B X G)
    (restrict : M.IsRestrictionOf (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) G F H)
    (h : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ L X R F J O Z₀ A p T S)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T S q C W)
    (h' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω κ B X R G J' O' Z' A' p' T' S')
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A' p' T' S' q' C' W')
    (repr : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f η)
    (nonempty : ∃ i v, Row i v a)
    (supportBound : ∀ n ξ, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n L a →
      Maximum L a n ξ → M.mem ξ B),
    ∃ g n ξ E_short,
      M.IsSetInjectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) g C' C ∧
      (∀ a₀ f₀ E₀ E₁, YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' a₀ f₀ E₀ →
        (Row E₀ E₁ g ↔ YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a₀ f₀ E₁)) ∧
      M.mem a J' ∧ M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n B a ∧
      Maximum L a n ξ ∧
      Maximum B a n ξ ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' a f E_short ∧ Row E_short η g := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_bounded_support_restriction_representative_l
