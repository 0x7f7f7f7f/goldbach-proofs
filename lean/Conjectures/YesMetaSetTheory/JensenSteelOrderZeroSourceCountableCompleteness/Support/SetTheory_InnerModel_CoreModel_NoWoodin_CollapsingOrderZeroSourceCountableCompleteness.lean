import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroBackgroundFilter
import YesMetaZFC.Model.SetTheory.Source.OmegaClosed

/-! # Source countable completeness for the order-zero stabilization step

The ambient countable graph is first put into the source by bounded omega
closure.  Source normality then gives a measure-one intersection and a point
in it.  The relative graph interface reads the original ambient graph entry
back, so the returned point is the same source point supplied by normality.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A source-internal common point for an actual source graph.  The index set
`d`, the graph `g`, the measure-one intersection `C`, and the point `v` are all
elements of the relative source structure. -/
structure Js_order_zero_source_common_point_d
    {X : M.Domain} (ne : Nonempty {x // M.mem x X})
    (κ U d g C v : (rt_model_l X ne).Domain) : Prop where
  family_mem : (rt_model_l X ne).mem d κ
  function : Fn0_d d U g
  intersection_mem : (rt_model_l X ne).mem C U
  v_mem : (rt_model_l X ne).mem v C
  point : ∀ j, (rt_model_l X ne).mem j d → ∀ B,
    (rt_model_l X ne).mem B U → Rd_entry_d j B g →
      (rt_model_l X ne).mem v B

/-- Internal normality supplies the source-internal common-point certificate
for a background graph already known to belong to the source. -/
theoremₛ js_order_zero_source_common_point_l
    {ω μ K X R U F : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (hU : M.mem U X)
    (normal : Nm_measure_d (M := rt_model_l X ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨U, hU⟩)
    (hωμ : M.mem ω μ) (hF : M.mem F X) (hfn : Fn0_d ω U F) :
    ∃ C v : (rt_model_l X ⟨⟨μ, hμ⟩⟩).Domain,
      Js_order_zero_source_common_point_d ⟨⟨μ, hμ⟩⟩
        ⟨μ, hμ⟩ ⟨U, hU⟩ ⟨ω, owner.transitive μ hμ ω hωμ⟩ ⟨F, hF⟩ C v := by
  let ne : Nonempty {x // M.mem x X} := ⟨⟨μ, hμ⟩⟩
  let W := rt_model_l X ne
  let u : W.Domain := ⟨U, hU⟩
  let d : W.Domain := ⟨ω, owner.transitive μ hμ ω hωμ⟩
  let g : W.Domain := ⟨F, hF⟩
  have gu : Fn0_d d u g := (rt_fn_l owner.transitive ne Z.1 d u g).mpr hfn
  obtain_dep ⟨C, hC, inter⟩ := normal.complete d hωμ g gu
  obtain_dep ⟨v, hv⟩ := normal.ultra.2.1 C hC
  have hvInter := (inter v).mp hv
  exact ⟨C, v, ⟨hωμ, gu, hC, hv, hvInter.2⟩⟩

/-- Bounded omega closure turns the source-internal common point into the
ambient `Cc_d` interface on the source-owned measure base. -/
theoremₛ js_order_zero_source_bounded_omega_cc_l
    {ω μ K X R U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (measure : Js_phalanx_normal_measure_d X μ U)
    (closed : Sc_bounded_omega_closed_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hωμ : M.mem ω μ) :
    Cc_d ω μ U := by
  obtain_dep ⟨hμ, hU, normal⟩ := measure
  obtain_dep ⟨c, model⟩ := owner.code
  let ne : Nonempty {x // M.mem x X} := ⟨⟨μ, hμ⟩⟩
  let W := rt_model_l X ne
  have hωX : M.mem ω X := owner.transitive μ hμ ω hωμ
  intro F hF
  have hFX : M.mem F X :=
    (sc_bounded_omega_closed_mem_l (ZF.modelsKP Z) owner.omega owner.transitive model hωX).mp
      closed U hU F hF
  let g : W.Domain := ⟨F, hFX⟩
  obtain_dep ⟨C, v, common⟩ :=
    js_order_zero_source_common_point_l Z owner hμ hU normal hωμ hFX hF
  have hvμ : M.mem v.val μ :=
    normal.ultra.1.1 C common.intersection_mem v common.v_mem
  refine ⟨v.val, hvμ, ?_⟩
  intro n B hn hnB
  have hnX : M.mem n X := owner.transitive ω hωX n hn
  have hBU : M.mem B U := (hF.bound_l hnB).2
  have hBX : M.mem B X := owner.transitive U hU B hBU
  let j : W.Domain := ⟨n, hnX⟩
  let b : W.Domain := ⟨B, hBX⟩
  have edge : Rd_entry_d j b g :=
    (rt_entry_l owner.transitive ne Z.1 j b g).mpr hnB
  exact common.point j hn b hBU edge

/-- The explicit source `V_sourceHeight` has bounded omega closure at every
limit height.  Source countability is exactly `ω ∈ μ`; no ambient countable
completeness of the measure base is assumed. -/
theoremₛ js_order_zero_v_bounded_omega_measure_cc_l
    {ω μ K X R U sourceHeight : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hsourceHeight : M.IsLimitOrdinal sourceHeight)
    (hV : V_d (kp_pair_l (ZF.modelsKP Z)) sourceHeight X)
    (measure : Js_phalanx_normal_measure_d X μ U)
    (hωμ : M.mem ω μ) : Cc_d ω μ U := by
  have sourceMeasure := measure
  obtain_dep ⟨hμ, _, _⟩ := sourceMeasure
  obtain_dep ⟨c, model⟩ := owner.code
  have hωX : M.mem ω X := owner.transitive μ hμ ω hωμ
  have closed : Sc_bounded_omega_closed_d (kp_pair_l (ZF.modelsKP Z)) ω X R :=
    sc_v_bounded_omega_closed_l (ZF.modelsKP Z) owner.omega hsourceHeight hV hωX model
  exact js_order_zero_source_bounded_omega_cc_l Z owner measure closed hωμ

/-- Explicit-source version of the Round 86 consumer.  It discharges the
ambient `Cc_d` premise and calls the unchanged background-filter/stage
theorem. -/
theoremₛ js_collapsing_selected_order_zero_v_bounded_omega_background_stage_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode P sourceHeight : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K Q R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem Q X ∧
      Source_d X point Q ∧ M.IsLimitOrdinal point)
    (hP : M.IsPowerSetOf P point)
    (hsourceHeight : M.IsLimitOrdinal sourceHeight)
    (hV : V_d (kp_pair_l (ZF.modelsKP Z)) sourceHeight X)
    (hωpoint : M.mem ω point)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) :
    ∃ A, Js_order_zero_ambient_filter_d point measureCode P A ∧
      ∃ E c G p C T, Js_order_zero_stage_d Z point measureCode X E c G p C T := by
  have sourceFacts := fullSource
  have selectedFacts := selected
  obtain_dep ⟨K, Q, R, owner, hQ, sourcePower, lim⟩ := sourceFacts
  obtain_dep ⟨_, _, _, _, _, measure, _⟩ := selectedFacts
  have complete : Cc_d ω point measureCode :=
    js_order_zero_v_bounded_omega_measure_cc_l Z owner hsourceHeight hV measure hωpoint
  exact js_collapsing_selected_order_zero_background_stage_l Z selected fullSource hP
    complete dc

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
