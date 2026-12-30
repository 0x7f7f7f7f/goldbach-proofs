import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCofinalityTrace
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureSequenceReturn
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # Least current order-zero measure in collapsing-weasel stabilization

The ambient cofinality class is constructed internally.  The current row codes
are then separated to obtain the actual domain of qualifying row indices, and
the least member of that domain is selected.  The stop branch excludes every
current row of ambient cofinality `ν`; the extend branch returns the selected
original row together with its measure-family and normal-measure certificates.

Global iteration termination and construction of the ultrapower step are not
proved here.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- An original current-stage row together with its Jensen row tag. -/
def Js_current_order_zero_row_tag_d
    (rows rowIndex row criticalPoint extenderCode : M.Domain) : Prop :=
  M.mem row rows ∧ Rd_triple_d row rowIndex criticalPoint extenderCode

/-- Construct the ambient cofinality-`ν` trace below `δ`.  This is an internal
separation construction, not a supplied set of bad points. -/
theoremₛ js_collapsing_ambient_cofinality_trace_l
    {ν δ θ : M.Domain}
    (cfδ : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) θ δ)
    (regularν : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) ν) (small : M.mem ν θ)
    (club : Oc_club_d δ δ) :
    ∃ traceSet, ∀ point, M.mem point traceSet ↔
      M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point := by
  obtain ⟨traceSet, read, _, _⟩ :=
    tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP Z)) Z cfδ regularν small club
  exact ⟨traceSet, read⟩

include Z in
/-- The current-stage domain of qualifying row indices.  Membership tests the
actual current row codes and their original triple tags, not a given bad-point
set or a given least bad point. -/
theoremₛ js_collapsing_current_qualifying_indices_l
    {traceSet rows rowIndex : M.Domain} :
    ∃ qualifying, ∀ point, M.mem point qualifying ↔
      M.mem point traceSet ∧ ∃ row, M.mem row rows ∧
        ∃ extenderCode, Rd_triple_d row rowIndex point extenderCode := by
  obtainₛ qualifying, read := ⟪point ∈ traceSet | ∃ row ∈ rows,
    ∃ extenderCode, rd_triple0_sat_l(row, rowIndex, point, extenderCode)⟫ via Z
  exact ⟨qualifying, read⟩

/-- Select the least measurable point below `δ` represented by a current
order-zero row of ambient cofinality `ν`.  The extend branch preserves the
selected original row code and produces both certificates used by the actual
phalanx-return consumer. -/
theoremₛ js_collapsing_stabilization_least_current_measure_l
    {ω ν δ θ X rows rowIndex : M.Domain}
    (limδ : M.IsLimitOrdinal δ) (cfδ : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) θ δ)
    (regularν : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) ν) (small : M.mem ν θ)
    (club : Oc_club_d δ δ)
    (rowFamily : ∀ row point extenderCode,
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode →
      Em_source_d ω point rowIndex X extenderCode)
    (rowMeasure : ∀ row point extenderCode,
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode →
      ∃ measureCode, Js_phalanx_normal_measure_d X point measureCode) :
    (¬ ∃ point row extenderCode,
      M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point ∧
        Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode) ∨
    ∃ point row extenderCode measureCode,
      M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point ∧
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode ∧
      Em_source_d ω point rowIndex X extenderCode ∧
      Js_phalanx_normal_measure_d X point measureCode ∧
      ∀ earlier, M.mem earlier point → ¬ ∃ row' extenderCode',
        M.mem earlier δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν earlier ∧
        Js_current_order_zero_row_tag_d rows rowIndex row' earlier extenderCode' := by
  obtain ⟨traceSet, trace⟩ :=
    js_collapsing_ambient_cofinality_trace_l Z cfδ regularν small club
  obtain ⟨qualifying, read⟩ :=
    js_collapsing_current_qualifying_indices_l Z (traceSet := traceSet)
      (rows := rows) (rowIndex := rowIndex)
  classical
  by_cases extend : ∃ point row extenderCode,
      M.mem point traceSet ∧
        Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode
  · obtain ⟨point₀, row₀, extenderCode₀, point₀Trace, tag₀⟩ := extend
    have point₀Qualifying : M.mem point₀ qualifying :=
      (read point₀).mpr ⟨point₀Trace, row₀, tag₀.1, extenderCode₀, tag₀.2⟩
    obtain ⟨point, pointQualifying, least⟩ := limδ.1.wellOrder.least qualifying
      (fun earlier earlierQualifying =>
        ((trace earlier).mp ((read earlier).mp earlierQualifying).1).1)
      ⟨point₀, point₀Qualifying⟩
    obtain ⟨pointTrace, row, rowRows, extenderCode, triple⟩ :=
      (read point).mp pointQualifying
    obtain ⟨pointδ, cofinality⟩ := (trace point).mp pointTrace
    have tag : Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode :=
      ⟨rowRows, triple⟩
    obtain ⟨measureCode, measure⟩ := rowMeasure row point extenderCode tag
    refine Or.inr ⟨point, row, extenderCode, measureCode, pointδ, cofinality,
      tag, rowFamily row point extenderCode tag, measure, ?_⟩
    intro earlier earlierPoint bad
    obtain ⟨row', extenderCode', earlierδ, earlierCofinality, tag'⟩ := bad
    have earlierQualifying : M.mem earlier qualifying := (read earlier).mpr
      ⟨(trace earlier).mpr ⟨earlierδ, earlierCofinality⟩,
        row', tag'.1, extenderCode', tag'.2⟩
    rcases least earlier earlierQualifying with same | later
    · have eq := Z.1.eq_of_same_members point earlier same
      exact KP.mem_irrefl_d (ZF.modelsKP Z) point (eq.symm ▸ earlierPoint)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) point ((limδ.1.mem pointδ).transitive earlier earlierPoint point later)
  · left
    rintro ⟨point, row, extenderCode, pointδ, cofinality, tag⟩
    exact extend ⟨point, row, extenderCode,
      (trace point).mpr ⟨pointδ, cofinality⟩, tag⟩

/-- Concrete consumer of the stop branch: no current order-zero row remains at
a point of ambient cofinality `ν` below `δ`. -/
theoremₛ js_collapsing_stabilization_stop_property_l
    {ν δ rows rowIndex : M.Domain}
    (stop : ¬ ∃ point row extenderCode,
      M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point ∧
        Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode) :
    ∀ point, M.mem point δ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point →
      ¬ ∃ row extenderCode,
        Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode := by
  intro point pointδ cofinality ⟨row, extenderCode, tag⟩
  exact stop ⟨point, row, extenderCode, pointδ, cofinality, tag⟩

/-- Actual consumer of the least-measure producer.  It converts the raw stop
branch into the paper's no-bad-current-row property and passes the extend
branch through unchanged for the ultrapower step. -/
theoremₛ js_collapsing_stabilization_current_stage_l
    {ω ν δ θ X rows rowIndex : M.Domain}
    (limδ : M.IsLimitOrdinal δ) (cfδ : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) θ δ)
    (regularν : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) ν) (small : M.mem ν θ)
    (club : Oc_club_d δ δ)
    (rowFamily : ∀ row point extenderCode,
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode →
      Em_source_d ω point rowIndex X extenderCode)
    (rowMeasure : ∀ row point extenderCode,
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode →
      ∃ measureCode, Js_phalanx_normal_measure_d X point measureCode) :
    (∀ point, M.mem point δ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point →
      ¬ ∃ row extenderCode,
        Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode) ∨
    ∃ point row extenderCode measureCode,
      M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point ∧
      Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode ∧
      Em_source_d ω point rowIndex X extenderCode ∧
      Js_phalanx_normal_measure_d X point measureCode ∧
      ∀ earlier, M.mem earlier point → ¬ ∃ row' extenderCode',
        M.mem earlier δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν earlier ∧
        Js_current_order_zero_row_tag_d rows rowIndex row' earlier extenderCode' := by
  rcases js_collapsing_stabilization_least_current_measure_l Z limδ cfδ regularν
    small club rowFamily rowMeasure with stop | extend
  · left
    exact js_collapsing_stabilization_stop_property_l Z stop
  · right
    exact extend

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
