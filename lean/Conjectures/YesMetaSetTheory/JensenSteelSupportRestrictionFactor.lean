import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor.SupportFactor

theorem Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω κ K L X R F B J O U A p T V q c C W : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F)
    (below : M.MemberSubset B L)
    (full : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O U A p T V)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T V q C W)
    (model : YesMetaZFC.SetTheory.Internal.Smdl_d I c C W),
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
      YesMetaZFC.SetTheory.Fseq_space_d I ω B H ∧ M.IsRestrictionOf I G F H ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ B X G ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧
      YesMetaZFC.SetTheory.Internal.Smdl_d I c₀ C₀ W₀ ∧
      YesMetaZFC.SetTheory.Internal.Di_elementary_d I ω O₀ A₀ p₀ T₀ V₀ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c₀ c C₀ C g ∧
      ∀ a f E E', YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q₀ a f E →
        (entry E E' g ↔ YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f E') := by
  intro M Z
  dsimp only
  intro ω κ K L X R F B J O U A p T V q c C W
  intro source family coherent below full limit model
  exact YesMetaZFC.SetTheory.LargeCardinal.ep_support_factor_l Z
    source family coherent below full limit model
