import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCompatibility
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtendersFromCommonThickRange.CoverComparisonCommonThickness

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonExtendersFromCommonThickRange :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ K X R sourceCode Y S targetCode f g L L' E E' t t' θ O O' C
      leftOrdinalGraph rightOrdinalGraph δL δR height κHeight τ
      sourceAllowedL sourceAllowedR targetAllowed leftSeed rightSeed
      labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I targetCode Y S)
    (ty : M.TransitiveSet Y)
    (leftLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d ZC ω κ X sourceCode Y targetCode f L E t)
    (rightLeg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d ZC ω κ X sourceCode Y targetCode g L' E' t')
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem E O)
    (leftAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem E' O')
    (rightAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples)
    (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y labels eval targetEval f)
    (rightRows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y labels eval targetEval g)
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x g)
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (tailFixed : ∀ x, M.mem x θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x t)
    (tailFixed' : ∀ x, M.mem x θ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x t')
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κHeight height)
    (regular : M.IsRegularCardinal I τ)
    (ωsmall : M.mem ω κHeight) (τsmall : M.mem τ κHeight)
    (leftOrdinal : M.IsCofinalOrdinalSequence I leftOrdinalGraph δL height)
    (rightOrdinal : M.IsCofinalOrdinalSequence I rightOrdinalGraph δR height)
    (leftAgrees : ∀ a b, M.PairMember I a b leftOrdinalGraph → M.PairMember I a b f)
    (rightAgrees : ∀ a b, M.PairMember I a b rightOrdinalGraph → M.PairMember I a b g)
    (leftStrong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δL τ sourceAllowedL leftSeed)
    (rightStrong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δR τ sourceAllowedR rightSeed)
    (leftContinuous : ∀ a b, M.mem a leftSeed → M.IsCofinality I τ a →
      M.PairMember I a b leftOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z leftOrdinalGraph ∧ M.mem y z)
    (rightContinuous : ∀ a b, M.mem a rightSeed → M.IsCofinality I τ a →
      M.PairMember I a b rightOrdinalGraph →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z rightOrdinalGraph ∧ M.mem y z)
    (leftAllowed : ∀ a b, M.mem a leftSeed → M.mem a sourceAllowedL →
      M.PairMember I a b leftOrdinalGraph → M.mem b targetAllowed)
    (rightAllowed : ∀ a b, M.mem a rightSeed → M.mem a sourceAllowedR →
      M.PairMember I a b rightOrdinalGraph → M.mem b targetAllowed)
    (cover : ∀ commonRange,
      (∀ y, M.mem y commonRange ↔
        (∃ x, M.PairMember I x y f) ∧ (∃ x, M.PairMember I x y g)) →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y height τ targetAllowed commonRange →
      ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔
          ∃ y, (M.mem y commonRange ∨ M.mem y C) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) →
          YesMetaZFC.SetTheory.Fc_hull_d I ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ YesMetaZFC.SetTheory.Mc_iso_d H N F ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N),
    ∃ H G, YesMetaZFC.SetTheory.Fseq_space_d I ω θ H ∧ M.IsRestrictionOf I G E H ∧ M.IsRestrictionOf I G E' H ∧
      ∀ n a U W, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n θ a → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U E → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a W E' → U = W := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_original_extenders_of_ranges_l
