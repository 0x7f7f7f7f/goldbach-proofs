import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonAgreement
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonTail
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonRestriction

/-! # Jensen–Steel 5.6 的共同长度限制

在原两条比较腿上，尾图的逐点固定性和实际坍塌壳的覆盖给出全部
有限支撑上的一致性。两个首用扩张子的源内限制成为同一实际函数图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原比较腿的共同截取。分类到同一临界点的两条实际腿后，各元数的原壳
    覆盖与尾图在共同截点以下的固定性足以构造同一个源内限制。 -/
theoremₛ js_cover_comparison_extender_restrict_l
    {ω κ K X R c Y S d f g L L' E E' t t' θ Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (leftLeg : Js_cover_measure_leg_d V ω κ X c Y d f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κ X c Y d g L' E' t')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (tailFixed : ∀ x, M.mem x θ → Rd_entry_d x x t)
    (tailFixed' : ∀ x, M.mem x θ → Rd_entry_d x x t')
    (cover : ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ Mc_iso_d H N F ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N) :
    ∃ H G, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω θ H ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) G ∧ Em_source_d ω κ θ X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ θ X G ∧
      (∀ a W, Rd_entry_d a W G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U E ∧
        ∀ A, M.mem A W ↔ M.mem A X ∧ M.mem A U) ∧
      ∀ a W, Rd_entry_d a W G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U E' ∧
        ∀ A, M.mem A W ↔ M.mem A X ∧ M.mem A U := by
  have leftData := leftLeg
  have rightData := rightLeg
  obtain_dep ⟨_, _, _, _, _, left, leftCoherent, _⟩ := leftData
  obtain_dep ⟨_, _, _, _, _, right, rightCoherent, _⟩ := rightData
  apply js_cover_common_source_extender_l (ZFC.models_zf_l V) source below below' left right leftCoherent rightCoherent
  apply js_cover_measure_agree_all_supports_l (ZFC.models_zf_l V) source left right leftCoherent rightCoherent below below'
  intro n a U W D hn ha injective hD au aw
  obtain ⟨domain, hullCover⟩ := cover n D hn hD
  have fixedA := leftLeg.support_fixed_l V source oκ mx my ty below tailFixed hn ha injective
  have fixedA' := rightLeg.support_fixed_l V source oκ mx my ty below' tailFixed' hn ha injective
  exact js_cover_comparison_component_agree_l V source oκ mx my ty leftLeg rightLeg hn hD
    sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans domain
    leftFixed rightFixed hullCover a U W (ha.mono_target_l below) (ha.mono_target_l below') injective au aw fixedA fixedA'

/-- 对原树上实际所属的两个扩张子，比较给出同一限制，并排除截点以下出现两个不同原分量。 -/
theoremₛ js_cover_comparison_original_extenders_l
    {ω κ K X R c Y S d f g L L' E E' t t' θ O O' Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (leftLeg : Js_cover_measure_leg_d V ω κ X c Y d f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κ X c Y d g L' E' t')
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem E O) (leftAgree : Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem E' O') (rightAgree : Ea_agree_d ω κ O' X)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (tailFixed : ∀ x, M.mem x θ → Rd_entry_d x x t)
    (tailFixed' : ∀ x, M.mem x θ → Rd_entry_d x x t')
    (cover : ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ Mc_iso_d H N F ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N) :
    ∃ H G, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω θ H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) G E H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) G E' H ∧
      ∀ n a U W, M.mem n ω → Fn0_d n θ a → Rd_entry_d a U E → Rd_entry_d a W E' → U = W := by
  obtain_dep ⟨H, G, supports, fn, _, _, leftRead, rightRead⟩ := js_cover_comparison_extender_restrict_l V
    source oκ mx my ty leftLeg rightLeg sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows
    common lowerTrans leftFixed rightFixed below below' tailFixed tailFixed' cover
  obtain_dep ⟨_, _, _, _, _, left, _⟩ := leftLeg
  obtain_dep ⟨_, _, _, _, _, right, _⟩ := rightLeg
  have l := js_cover_original_extender_restriction_l (ZFC.models_zf_l V) leftOwner leftOwned leftAgree left fn.1 leftRead
  have r := js_cover_original_extender_restriction_l (ZFC.models_zf_l V) rightOwner rightOwned rightAgree right fn.1 rightRead
  refine ⟨H, G, supports, l, r, fun n a U W hn ha au aw => ?_⟩
  have hH := (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ha⟩
  exact fn.2 a U W ((l.2 a U).mpr ⟨hH, au⟩) ((r.2 a W).mpr ⟨hH, aw⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
