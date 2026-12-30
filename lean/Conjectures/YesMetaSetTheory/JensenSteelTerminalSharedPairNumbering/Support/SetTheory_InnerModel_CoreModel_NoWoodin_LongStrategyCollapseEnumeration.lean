import YesMetaZFC.Model.Forcing.Collapse.NameCode
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseRealCode
import YesMetaZFC.SetTheory.Card.CountableUnion


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

theoremₛ Lcrt_countable_union_carrier_bound_l
    {ω δ Carriers Union : M.Domain}
    (hω : M.IsOmega ω)
    (hδ : M.IsInfiniteCardinal (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω δ)
    (smallCarriers : M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Carriers ω)
    (small : ∀ X, M.mem X Carriers → M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X δ)
    (union : M.IsUnionOf Union Carriers) :
    M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Union δ := by
  obtain_dep ⟨f, fSpec⟩ := smallCarriers
  obtain_dep ⟨g, gSpec⟩ := hδ.2
  have familyBound := ZF.exists_compositionInjection (ZFC.models_zf_l hZFC) (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) fSpec gSpec
  exact ZFC.infinite_union_l (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) hZFC hω hδ familyBound union small

theoremₛ Lcrt_fseq_union_enumeration_l
    {ω δ B R Carriers Union b : M.Domain}
    (hω : M.IsOmega ω)
    (hδ : M.IsInfiniteCardinal (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω δ)
    (space : Fseq_space_d (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω δ B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B)
    (smallCarriers : M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Carriers ω)
    (small : ∀ X, M.mem X Carriers → M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X δ)
    (union : M.IsUnionOf Union Carriers)
    (inh : ∃ x, M.mem x Union)
    {G : M.Domain → Prop} (generic : Generic_d M B R B G) (hb : G b)
    (j : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B G).Domain)
    (inj : Function.Injective j)
    (full : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R B G).mem y (j a) ↔
      ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R B G t (j a)) :
    let N := extension_l M (ZFC.models_zf_l hZFC) B R B G
    ∃ E, Fn0_d (j ω) (j Union) E ∧
      ∀ x, N.mem x (j Union) → ∃ i, Rd_entry_d i x E := by
  have hN : (extension_l M (ZFC.models_zf_l hZFC) B R B G).Models ZFC :=
    preserves_zfc_l O hZFC generic
  have hNZF : (extension_l M (ZFC.models_zf_l hZFC) B R B G).Models ZF := ZFC.models_zf_l hN
  have bound : M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Union δ :=
    Lcrt_countable_union_carrier_bound_l hZFC hω hδ smallCarriers small union
  obtain_dep ⟨E, function, onto⟩ :=
    fseq_small_enumeration_l (ZFC.models_zf_l hZFC) O hω space order bound inh generic hb j inj full checks
  exact ⟨E, fn0_of_function_l (ZF.modelsKP hNZF) function, fun x hx => by
    obtain_dep ⟨i, _, edge⟩ := onto x hx
    exact ⟨i, edge⟩⟩

theoremₛ Lcrt_tree_real_exists_of_fseq_union_l
    {ω δ B R Carriers Union b : M.Domain}
    (hω : M.IsOmega ω)
    (hδ : M.IsInfiniteCardinal (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω δ)
    (space : Fseq_space_d (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω δ B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B)
    (smallCarriers : M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) Carriers ω)
    (small : ∀ X, M.mem X Carriers → M.CardinalLessOrEqual (kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X δ)
    (union : M.IsUnionOf Union Carriers)
    (inh : ∃ x, M.mem x Union)
    {G : M.Domain → Prop} (generic : Generic_d M B R B G) (hb : G b)
    (j : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R B G).Domain)
    (inj : Function.Injective j)
    (full : ∀ a y, (extension_l M (ZFC.models_zf_l hZFC) B R B G).mem y (j a) ↔
      ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R B G t (j a)) :
    let N := extension_l M (ZFC.models_zf_l hZFC) B R B G
    let hN := preserves_zfc_l O hZFC generic
    let hNZF := ZFC.models_zf_l hN
    ∀ H T Q Gmap : N.Domain, ∃ E W Code Real tag,
      Lcrt_tree_real_d hNZF (j ω) (j Union) H T Q Gmap E W Code Real tag := by
  have hN : (extension_l M (ZFC.models_zf_l hZFC) B R B G).Models ZFC :=
    preserves_zfc_l O hZFC generic
  have hNZF : (extension_l M (ZFC.models_zf_l hZFC) B R B G).Models ZF := ZFC.models_zf_l hN
  have hωN : (extension_l M (ZFC.models_zf_l hZFC) B R B G).IsOmega (j ω) :=
    image_omega_kp_l (e := j) (hi := inj) (he := full) (ZFC.models_zf_l hZFC) (ZF.modelsKP hNZF) hω
  dsimp only
  intro H T Q Gmap
  obtain_dep ⟨E, enumeration, onto⟩ :=
    Lcrt_fseq_union_enumeration_l hZFC hω hδ space order O smallCarriers small union inh
      generic hb j inj full checks
  obtain_dep ⟨W, Code, real, tag, verified⟩ :=
    lcrt_tree_real_exists_l hNZF (H := H) (T := T) (Q := Q) (G := Gmap)
      hωN enumeration onto
  exact ⟨E, W, Code, real, tag, verified⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
