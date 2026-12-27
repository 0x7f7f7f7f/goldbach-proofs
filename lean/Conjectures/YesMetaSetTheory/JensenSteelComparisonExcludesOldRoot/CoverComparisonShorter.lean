import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCompatibility

/-! # 两个原比较扩张子的较短图

Jensen–Steel 5.6 与 Steel 5.1。共同截点取两侧支撑长度中的较小者时，
共同限制的支撑覆盖整个较短原图。由图的外延性得到原扩张子之间的限制关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Zf : M.Models ZF)

/-- 完整的有限支撑空间覆盖原扩张子图的每一行。 -/
theoremₛ js_cover_full_support_restriction_eq_l
    {ω κ ℓ X F H G : M.Domain}
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Zf)) F)
    (family : Em_source_d ω κ ℓ X F) (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Zf)) ω ℓ H)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Zf)) G F H) : G = F := by
  apply restriction.1.eq_of_pairMember_iff Zf.1 graph
  intro a U
  refine (restriction.2 a U).trans ⟨And.right, fun row => ⟨?_, row⟩⟩
  obtain_dep ⟨n, _, hn, ha, _, _⟩ := family.measure a U row
  exact (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Zf) ha⟩

variable (V : M.Models ZFC)

/-- 在较短原扩张子的全长上有共同限制时，较短原图本身就是较长原图的
    限制。两个原图等长时也保留原支撑空间。 -/
theoremₛ js_cover_comparison_shorter_extender_l
    {ω κ K X R c Y S d f g ℓ ℓ' F F' t t' θ O O' Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (leftLeg : Js_cover_measure_leg_d V ω κ X c Y d f ℓ F t)
    (rightLeg : Js_cover_measure_leg_d V ω κ X c Y d g ℓ' F' t')
    (leftOwner : M.TransitiveSet O) (leftOwned : M.mem F O) (leftAgree : Ea_agree_d ω κ O X)
    (rightOwner : M.TransitiveSet O') (rightOwned : M.mem F' O') (rightAgree : Ea_agree_d ω κ O' X)
    (leftGraph : M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F) (rightGraph : M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (shorter : θ = ℓ ∨ θ = ℓ') (below : M.MemberSubset θ ℓ) (below' : M.MemberSubset θ ℓ')
    (tailFixed : ∀ x, M.mem x θ → Rd_entry_d x x t)
    (tailFixed' : ∀ x, M.mem x θ → Rd_entry_d x x t')
    (cover : ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
      ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N G, M.TransitiveSet N ∧ Mc_iso_d H N G ∧
          ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N) :
    ∃ H, Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω θ H ∧
      ((θ = ℓ ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F F' H) ∨ (θ = ℓ' ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F' F H)) := by
  obtain_dep ⟨H, G, supports, leftCut, rightCut, _⟩ := js_cover_comparison_original_extenders_l V
    source oκ mx my ty leftLeg rightLeg leftOwner leftOwned leftAgree rightOwner rightOwned rightAgree
    sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans leftFixed rightFixed
    below below' tailFixed tailFixed' cover
  refine ⟨H, supports, ?_⟩
  rcases shorter with hℓ | hℓ'
  · obtain_dep ⟨_, _, _, _, _, family, _⟩ := leftLeg
    have eq := js_cover_full_support_restriction_eq_l (ZFC.models_zf_l V) leftGraph family (hℓ ▸ supports) leftCut
    exact Or.inl ⟨hℓ, eq ▸ rightCut⟩
  · obtain_dep ⟨_, _, _, _, _, family, _⟩ := rightLeg
    have eq := js_cover_full_support_restriction_eq_l (ZFC.models_zf_l V) rightGraph family (hℓ' ▸ supports) rightCut
    exact Or.inr ⟨hℓ', eq ▸ leftCut⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
