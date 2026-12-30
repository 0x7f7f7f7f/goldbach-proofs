import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier.StackLimitCarrier
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularHullSuccessorCertification

/-! # 4.19(a) 与 4.24 的局部高度族接口

从实际候选族构造 Jensen 并栈，再把同一个并栈高度送入
`stacking_regular_hull_successor_cert_l` 的 hull-certified 严格局部界。

最后的反制接口只使用局部界 `δ < Ω` 和候选族在 `δ` 以下的高度读回；它不
假设整个栈的共尾数下界。若一个大小由局部认证控制的候选族共尾于 `Ω`，
则取其并栈高度 `δ` 本身作为共尾论证的序数，立即与 `δ < Ω` 矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}}

/-- 局部高度界的最小可消费记录。`heights` 必须从实际并栈读出，不能另取
    一个与候选高度无关的序数界。 -/
structure Js_stack_candidate_local_height_bound_d
    (Z : M.Models ZF) (Ω Cfamily δ : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  bound : M.mem δ Ω
  heights : ∀ {r X η P A : M.Domain}, M.mem r Cfamily →
    Rd_quad_d r X η P A → M.mem η δ

section SelectedCutpoint

variable (Z : M.Models ZF)

include Z in
/-- 局部严格高度界直接反制共尾候选族。这里没有整个栈共尾数下界假设；
    矛盾来自同一个并栈高度既严格小于 `Ω`，又被共尾族越过。 -/
theoremₛ js_stack_candidate_local_height_bound_not_cofinal_l
    {Ω Cfamily δ : M.Domain}
    (localBound : Js_stack_candidate_local_height_bound_d Z Ω Cfamily δ)
    (cofinal : ∀ α, M.mem α Ω → ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem α η) : False := by
  obtain_dep ⟨r, X, η, P, A, hr, row, δη⟩ := cofinal δ localBound.bound
  exact KP.mem_irrefl_d (ZF.modelsKP Z) δ
    (localBound.ordinal.transitive η (localBound.heights hr row) δ δη)

end SelectedCutpoint

section HullCertifiedFamily

variable (C : M.Models ZFC)

/-- 实际候选族的并栈高度满足 hull-certified 严格局部界。构造使用同一个
    `Seq`、`Carrier` 和 `δ`；局部认证也消费同一个 `Carrier`、`Seq` 以及原比较
    映射 `kmap` 上的两条边。结论保留完整并栈读回和局部坍塌认证。 -/
theoremₛ js_stack_candidate_hull_certified_union_height_l
    {ω Ω κ θ Cfamily targetStack targetE
      psrc csrc Rsrc Sdst Tdst Xsrc Psrc fsrc kmap : M.Domain}
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (limθ : M.IsLimitOrdinal θ) (Ωθ : M.mem Ω θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ Tdst)
    (moved : M.mem κ Ω)
    (trPsrc : M.TransitiveSet Psrc) (collapse : Mc_iso_d Xsrc Psrc fsrc)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) psrc Psrc Rsrc) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) csrc Tdst Sdst)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω psrc csrc Psrc Tdst kmap)
    (reverse : ∀ x a, Rd_entry_d a x kmap ↔ Rd_entry_d x a fsrc)
    (κΩ : Rd_entry_d κ Ω kmap) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ kmap)
    (closedPsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Psrc → M.mem g Psrc)
    (closedXsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Xsrc → M.mem g Xsrc)
    (familyMem : M.mem Cfamily Psrc)
    (smallPsrc : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Psrc μ)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q Ω)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω)
    (powers : ∀ α U, M.mem α Ω → M.IsPowerSetOf U α →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U Ω)
    (countable : ∀ η W, M.mem η Ω → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U Ω ∧ M.mem μ θ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    ∃ Seq Carrier b δ Cut,
      M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      Ja_value_d Seq b Carrier ∧ Ra_height_d δ Carrier ∧
      Ra_cut_d Seq Carrier Cut ∧ Ja_value_d Cut b Carrier ∧
      (∀ x, M.mem x Carrier ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      (∀ p, M.mem p Seq ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      (∀ p, M.mem p Seq → Je_seq_index_below_d p δ) ∧
      (∀ p κ F, Rd_triple_d p δ κ F → ¬ M.mem p Seq) ∧
      (∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
        M.mem X Carrier ∧ M.mem η δ ∧ Je_seq_passive_cut_d Seq η P ∧
        Js_stack_top_rows_d Seq η A ∧
        ∃ a B, M.mem a b ∧ Ja_value_d Seq a X ∧ Ra_cut_d Seq X B ∧
          Ra_cut_d P X B) ∧
      (∀ γ, M.mem γ δ →
        ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧
          M.mem γ η ∧
          ∀ i κ F p, Rd_triple_d p i κ F → (i = γ ∨ M.mem i γ) →
            (M.mem p Seq ↔ M.mem p P)) ∧
      ∀ (stackEdge : Rd_entry_d Carrier targetStack kmap)
        (eEdge : Rd_entry_d Seq targetE kmap)
        (κCarrier : M.mem κ Carrier) (above : M.mem κ δ)
        (length : δ = Ω ∨ M.mem δ Ω),
        ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Cfamily μ ∧
          M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Carrier μ ∧
        Js_stack_candidate_local_height_bound_d (ZFC.models_zf_l C) Ω Cfamily δ ∧
        ∃ Full F D PowLocal PowBackground,
          Stacking_hull_collapse_fragment_d C ω κ Ω δ Carrier Seq Full F ∧
          Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ Ω δ Carrier Seq F ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D PowLocal ∧
          (∀ x, M.mem x D ↔ M.mem x Carrier ∧ M.MemberSubset x κ) ∧
          M.IsPowerSetOf PowLocal δ ∧ M.IsPowerSetOf PowBackground Ω ∧
          ∀ x z, Rd_entry_d x z F ↔ M.mem x Carrier ∧
            M.MemberSubset x κ ∧
            ∃ y, Rd_entry_d x y kmap ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a δ := by
  obtain_dep ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace,
    traceLevel, members, rows, rowBelow, noTriple, carrierData, localTrace⟩ :=
    js_stack_limit_carrier_l (ZFC.models_zf_l C) seed ordinal layers higher comparable
  have trCarrier : M.TransitiveSet Carrier :=
    ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) stack
  have ordδ : M.IsOrdinal δ :=
    KP.ordinal_of_transitive_l (ZF.modelsKP (ZFC.models_zf_l C))
      (fun i hi j ji => (heightδ j).mpr
        ⟨trCarrier i ((heightδ i).mp hi).1 j ji,
          ((heightδ i).mp hi).2.mem ji⟩)
      (fun i hi => ((heightδ i).mp hi).2)
  refine ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace, traceLevel,
    members, rows, rowBelow, noTriple, carrierData, localTrace, ?_⟩
  intro stackEdge eEdge κCarrier above length
  have carrierMem : M.mem Carrier Psrc :=
    map.1.1.input_mem_of_pairMember stackEdge
  have carrierSubset : M.MemberSubset Carrier Psrc := trPsrc Carrier carrierMem
  have familySubset : M.MemberSubset Cfamily Psrc := trPsrc Cfamily familyMem
  have smallFamilyCarrier : ∃ μ, M.mem μ Ω ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Cfamily μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Carrier μ := by
    obtain_dep ⟨μ, μΩ, _injPsrc, injPsrcSpec⟩ := smallPsrc
    obtainₛ _familyInj, familyInjSpec := ⟪Cfamily ↪ Psrc⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via familySubset
    obtainₛ _carrierInj, carrierInjSpec := ⟪Carrier ↪ Psrc⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via carrierSubset
    exact ⟨μ, μΩ, ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) familyInjSpec injPsrcSpec,
      ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) carrierInjSpec injPsrcSpec⟩
  obtain_dep ⟨μ, μΩ, smallFamily, smallCarrier⟩ := smallFamilyCarrier
  obtain_dep ⟨δΩ, Full, F, D, PowLocal, PowBackground, frag, cert, localFn,
    domain, localPow, backgroundPow, localRows⟩ :=
    stacking_regular_hull_successor_cert_l C
      (ω := ω) (θ := θ) (T := Tdst) (X := Xsrc) (γ := Ω) (κ := κ) (lam := δ)
      (targetStack := targetStack) (targetE := targetE) (c := csrc) (R := Rsrc)
      (S := Sdst) (P := Psrc) (f := fsrc) (k := kmap) (p := psrc)
      (Stack := Carrier) (E := Seq)
      wf hw wκ limθ Ωθ hT moved trPsrc collapse src dst map reverse κΩ fixed
      closedPsrc closedXsrc stackEdge eEdge trCarrier κCarrier ordδ heightδ above
      length smallPsrc smallE regular powers countable largeTarget
  have localBound : Js_stack_candidate_local_height_bound_d (ZFC.models_zf_l C) Ω Cfamily δ := by
    refine ⟨ordδ, δΩ, ?_⟩
    intro r X η P A hr row
    exact (carrierData hr row).2.1
  exact ⟨μ, μΩ, smallFamily, smallCarrier, localBound, Full, F, D, PowLocal, PowBackground,
    frag, cert, localFn, domain, localPow, backgroundPow, localRows⟩

end HullCertifiedFamily

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
