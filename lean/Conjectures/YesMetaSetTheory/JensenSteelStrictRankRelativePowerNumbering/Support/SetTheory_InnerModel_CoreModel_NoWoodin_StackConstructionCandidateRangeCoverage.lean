import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateUnionOrigin
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- If the two ordinal coordinates are below the actual Jensen height and the
    extender payload is in that carrier, closure forms the original tagged row
    in the carrier. The native predicate cut then contains that same row. -/
theoremₛ js_stack_candidate_native_row_of_components_l
    {E β X height passive row index point extender : M.Domain}
    (oβ : M.IsOrdinal β) (oheight : M.IsOrdinal height)
    (layer : Ja_value_d E β X) (heightRead : Ra_height_d height X)
    (cut : Ra_cut_d E X passive)
    (indexBelow : M.mem index height) (pointBelow : M.mem point index)
    (extenderMem : M.mem extender X) (rowMem : M.mem row E)
    (tag : Rd_triple_d row index point extender) :
    M.mem row passive := by
  have oi := oheight.mem indexBelow
  have pointHeight := oheight.transitive index indexBelow point pointBelow
  have indexMem := (heightRead index).mp indexBelow
  have pointMem := (heightRead point).mp pointHeight
  have close := (ja_value_closed_l (ZF.models_kpi_l Z) oβ layer).1
  have rowCarrier := close .triple index point extender indexMem.1 pointMem.1 extenderMem
    row (rd_triple_value_l Z.1 tag)
  exact (ra_cut_iff_l.mp cut row).mpr ⟨rowCarrier, rowMem⟩

include Z in
/-- Choose a certified candidate above the index of the actual indexed row.
    Recover its native passive membership from the fixed construction predicate,
    the candidate's Jensen layer, and the actual extender component. -/
theoremₛ js_stack_candidate_bounded_construction_to_union_l
    {ω θ Q E Owner rows Seq Cfamily stackHeight constructionPredicate
      stage row index point extender : M.Domain}
    (stageMem : M.mem stage θ)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (tag : Rd_triple_d row index point extender)
    (pointBelow : M.mem point index) (indexBelow : M.mem index stackHeight)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (native : ∀ {c X height passive top}, M.mem c Cfamily →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (payloadInPrefix : ∀ {c X height passive top : M.Domain},
      M.mem c Cfamily → Rd_quad_d c X height passive top →
      M.mem stage θ → Rd_entry_d stage row rows →
      Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender → M.mem index height → M.mem extender X)
    (unionRead : ∀ p, M.mem p Seq ↔ ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive) :
    M.mem row Seq := by
  obtain_dep ⟨c, X, height, passive, top, familyMem, candidate, below⟩ :=
    heights index indexBelow
  obtain_dep ⟨β, oβ, oh, layer, heightRead, cut⟩ := native familyMem candidate
  have extenderMem := payloadInPrefix familyMem candidate stageMem rowEntry application tag below
  exact (unionRead row).mpr ⟨c, X, height, passive, top, familyMem, candidate,
    js_stack_candidate_native_row_of_components_l Z oβ oh layer heightRead cut below
      pointBelow extenderMem predicateRow tag⟩

/-- The two directions give the bounded range/union equality when the
    construction predicate and the certified native prefixes come from the same
    construction. Top rows and padding have no strictly-below active witness. -/
theoremₛ js_stack_candidate_bounded_construction_union_iff_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate : M.Domain}
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows Cfamily)
    (activePayload : ∀ stage row, Rd_entry_d stage row rows →
      ∃ p κ L F, Rd_entry_d stage p E ∧ It_payload_d p κ L F)
    (indexed : Je_seq_indexed_d Seq)
    (rowBelow : ∀ row, M.mem row Seq → Je_seq_index_below_d row stackHeight)
    (unionRead : ∀ p, M.mem p Seq ↔ ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (native : ∀ {c X height passive top}, M.mem c Cfamily →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (activeComponents : ∀ {stage row index point extender}, M.mem stage θ →
      Rd_entry_d stage row rows → Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender →
      M.mem point index ∧ M.mem row constructionPredicate)
    (payloadInPrefix : ∀ {c X height passive top stage row index point extender},
      M.mem c Cfamily → Rd_quad_d c X height passive top →
      M.mem stage θ → Rd_entry_d stage row rows →
      Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender → M.mem index height → M.mem extender X) :
    ∀ row, M.mem row Seq ↔
      ∃ stage index point extender, M.mem stage θ ∧ Rd_entry_d stage row rows ∧
        Steel_indexed_application_d ω Q E Owner rows stage index ∧
        Rd_triple_d row index point extender ∧ M.mem index stackHeight := by
  intro row
  constructor
  · intro member
    obtain_dep ⟨stage, index, stageMem, rowEntry, application⟩ :=
      js_stack_construction_candidate_union_to_range_l Z
        (root := root) (treeOrder := T) (mapTable := G)
        moves origin activePayload indexed unionRead row member
    obtain_dep ⟨i, below, point, extender, tag⟩ := rowBelow row member
    have unpack := application
    obtain_dep ⟨_, _, selected, _, _, _, _, _, _, _, selectedEntry, _, selectedTag, _⟩ :=
      unpack
    have eq := moves.row_function.2 stage selected row selectedEntry rowEntry
    subst selected
    have same := (selectedTag.unique_l tag).1
    subst i
    exact ⟨stage, index, point, extender, stageMem, rowEntry, application, tag, below⟩
  · rintro ⟨stage, index, point, extender, stageMem, rowEntry, application, tag, below⟩
    obtain ⟨pointBelow, predicateRow⟩ := activeComponents stageMem rowEntry application tag
    exact js_stack_candidate_bounded_construction_to_union_l Z stageMem rowEntry application tag
      pointBelow below predicateRow heights native
      (fun hc hdata hs hr ha ht hb => payloadInPrefix hc hdata hs hr ha ht hb) unionRead

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
