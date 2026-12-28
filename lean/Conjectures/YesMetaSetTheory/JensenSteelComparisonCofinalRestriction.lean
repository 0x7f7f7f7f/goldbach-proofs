import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.Ord.Normal
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCofinalRestriction.CoverComparisonCofinalRestriction

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonCofinalRestriction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c d X R Y S f κ κ' s η δ θ : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y f)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X f κ κ')
    (sourceGraph : M.mem s X)
    (cofinal : YesMetaZFC.SetTheory.InnerModel.Fn0_d η δ s ∧ ∀ x, M.mem x δ → ∃ i, M.mem i η ∧ ∃ y, M.mem y δ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y s ∧ M.mem x y)
    (limitδ : M.IsLimitOrdinal δ)
    (fixed : M.mem η κ)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ θ f),
    ∃ q, M.IsCofinalOrdinalSequence I q δ θ ∧
      M.IsRestrictionOf I q f δ ∧
      ∀ a b, M.PairMember I a b q ↔ M.mem a δ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b f := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_smap_ordinal_restriction_cofinal_l
