import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonAgreement
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCompatibility

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let coded := YesMetaZFC.SetTheory.Internal.Smem_d I
  let finiteSequences := YesMetaZFC.SetTheory.Fseq_space_d I
  let leg := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_measure_leg_d V
  let rows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let trace (X H E G : M.Domain) : Prop :=
    ∀ a W, entry a W G ↔ M.mem a H ∧ ∃ U, entry a U E ∧
      ∀ A, M.mem A W ↔ M.mem A X ∧ M.mem A U
  ∀ {ω κ K X R c Y S d f g L L' E E' t t' θ Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : coded c X R) (my : coded d Y S) (ty : M.TransitiveSet Y)
    (leftLeg : leg ω κ X c Y d f L E t) (rightLeg : leg ω κ X c Y d g L' E' t')
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : finiteSequences ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : rows ω X Y labels eval targetEval f) (rightRows : rows ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, entry x y f) ∧ (∃ x, entry x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → entry x x f)
    (rightFixed : ∀ x, M.mem x C → entry x x g)
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (tailFixed : ∀ x, M.mem x θ → entry x x t)
    (tailFixed' : ∀ x, M.mem x θ → entry x x t')
    (cover : ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
      M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ entry x y f) →
          hull ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ YesMetaZFC.SetTheory.Mc_iso_d H N F ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N),
    (∃ H G, finiteSequences ω θ H ∧ M.IsSetFunction I G ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ θ X G ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ θ X G ∧
      trace X H E G ∧ trace X H E' G) ∧
    (∀ {O O' : M.Domain}
      (leftOwner : M.TransitiveSet O) (leftOwned : M.mem E O)
      (leftAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O X)
      (rightOwner : M.TransitiveSet O') (rightOwned : M.mem E' O')
      (rightAgree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ O' X),
      ∃ H G, finiteSequences ω θ H ∧ M.IsRestrictionOf I G E H ∧ M.IsRestrictionOf I G E' H ∧
        ∀ n a U W, M.mem n ω → fn n θ a → entry a U E → entry a W E' → U = W) := by
  intro M V
  dsimp only
  intro ω κ K X R c Y S d f g L L' E E' t t' θ Γ C labels keys eval tuples targetKeys targetEval
  intro source oκ mx my ty leftLeg rightLeg sourceGraph targetGraph tupleSpace tableDomain
    leftRows rightRows common lowerTrans leftFixed rightFixed below below' tailFixed tailFixed' cover
  constructor
  · exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_extender_restrict_l V
      source oκ mx my ty leftLeg rightLeg sourceGraph targetGraph tupleSpace tableDomain
      leftRows rightRows common lowerTrans leftFixed rightFixed below below' tailFixed tailFixed' cover
  · intro O O' leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_original_extenders_l V
      source oκ mx my ty leftLeg rightLeg leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
      sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans
      leftFixed rightFixed below below' tailFixed tailFixed' cover
