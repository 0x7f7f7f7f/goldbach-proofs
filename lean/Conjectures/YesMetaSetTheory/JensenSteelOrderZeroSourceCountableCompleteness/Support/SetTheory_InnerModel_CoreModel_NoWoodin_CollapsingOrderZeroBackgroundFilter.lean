import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroExtensionality
import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.CountableChoice

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_ambient_filter_d (μ U P A : M.Domain) : Prop where
  power : M.MemberSubset A P
  filter : IsFilter_d (ℳ := M) μ A
  proper : Proper_d (ℳ := M) A
  extension : M.MemberSubset U A
  read : ∀ s, M.mem s A ↔ M.mem s P ∧
    ∃ C, M.mem C U ∧ M.MemberSubset C s

include Z in
theoremₛ js_order_zero_ambient_filter_exists_l
    {μ U P : M.Domain} (hP : M.IsPowerSetOf P μ)
    (base : Base_d μ U) (proper : Proper_d (ℳ := M) U) :
    ∃ A, Js_order_zero_ambient_filter_d μ U P A := by
  obtainₛ A, read := ⟪s ∈ P | ∃ t ∈ U, t ⊆ s⟫ via Z
  have bounds s (hs : M.mem s A) : M.MemberSubset s μ :=
    (hP s).mp ((read s).mp hs).1
  have top : M.mem μ A := by
    refine (read μ).mpr ⟨(hP μ).mpr (fun _ h => h), μ, base.top, ?_⟩
    exact fun _ h => h
  have upward : ∀ s t, M.mem s A → M.MemberSubset s t →
      M.MemberSubset t μ → M.mem t A := by
    intro s t hs hst ht
    obtain ⟨_, C, hC, hCs⟩ := (read s).mp hs
    exact (read t).mpr ⟨(hP t).mpr ht, C, hC, fun x hx => hst x (hCs x hx)⟩
  have meet : ∀ s t, M.mem s A → M.mem t A →
      ∃ r, M.mem r A ∧ M.MemberSubset r s ∧ M.MemberSubset r t := by
    intro s t hs ht
    obtain ⟨_, C, hC, hCs⟩ := (read s).mp hs
    obtain ⟨_, D, hD, hDt⟩ := (read t).mp ht
    obtain_dep ⟨E, hE, hEC, hED⟩ := base.meet C D hC hD
    have hEA : M.mem E A := (read E).mpr
      ⟨(hP E).mpr (base.bounds E hE), E, hE, fun _ h => h⟩
    exact ⟨E, hEA, fun x hx => hCs x (hEC x hx),
      fun x hx => hDt x (hED x hx)⟩
  have hfilter : IsFilter_d (ℳ := M) μ A :=
    ⟨bounds, top, upward, meet⟩
  have hproper : Proper_d (ℳ := M) A := by
    intro s hs
    obtain ⟨_, C, hC, hCs⟩ := (read s).mp hs
    obtain_dep ⟨x, hx⟩ := proper C hC
    exact ⟨x, hCs x hx⟩
  have hextension : M.MemberSubset U A := by
    intro s hs
    exact (read s).mpr ⟨(hP s).mpr (base.bounds s hs), s, hs, fun _ h => h⟩
  exact ⟨A, ⟨fun s hs => (hP s).mpr (bounds s hs), hfilter, hproper,
    hextension, read⟩⟩

include Z in
theoremₛ js_order_zero_ambient_filter_point_l
    {ω μ U P A F : M.Domain}
    (ambient : Js_order_zero_ambient_filter_d μ U P A)
    (hω : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (baseComplete : Cc_d ω μ U)
    (hF : Fn0_d ω A F) :
    ∃ G v, Fn0_d ω U G ∧
      (∀ n B C, M.mem n ω → Rd_entry_d n B F → Rd_entry_d n C G →
        M.MemberSubset C B) ∧
      M.mem v μ ∧
      ∀ n B, M.mem n ω → Rd_entry_d n B F → M.mem v B := by
  obtainₛ D, hD := ⟪ω × U⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ R, hR := ⟪p ∈ D | ∃ n C, kpair0_sat_l(p, n, C) ∧
    ∃ B, rd_entry0_sat_l(n, B, F) ∧ C ⊆ B⟫ via Z
  have total : ∀ n, M.mem n ω → ∃ C, M.mem C U ∧ Rd_entry_d n C R := by
    intro n hn
    obtain_dep ⟨B, hBA, hnB⟩ := hF.2.1 n hn
    obtain_dep ⟨_, C, hC, hCB⟩ := (ambient.read B).mp hBA
    obtain ⟨pair, code⟩ := (kp_pair_l (ZF.modelsKP Z)).total n C
    have pairD := (hD pair).mpr ⟨n, hn, C, hC, code⟩
    exact ⟨C, hC, pair, code, (hR pair).mpr ⟨pairD, n, C, code, B, hnB, hCB⟩⟩
  obtain_dep ⟨G, hG, selected⟩ := dc_uniformize_l Z hω dc total
  have subordinate n B C (hn : M.mem n ω) (hnB : Rd_entry_d n B F)
      (hnC : Rd_entry_d n C G) : M.MemberSubset C B := by
    obtain_dep ⟨pair, code, pairR⟩ := selected n C hnC
    obtain_dep ⟨_, i, T, otherCode, B', hiB', included⟩ := (hR pair).mp pairR
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective code otherCode
    have equal := (fn0_function_l (ZF.modelsKP Z) hF).1.2 n B B' hnB hiB'
    exact equal.symm ▸ included
  obtain_dep ⟨v, hv, meet⟩ := baseComplete G hG
  refine ⟨G, v, hG, subordinate, hv, ?_⟩
  intro n B hn hnB
  obtain_dep ⟨C, hC, hnC⟩ := hG.2.1 n hn
  exact subordinate n B C hn hnB hnC v (meet n C hn hnC)

include Z in
theoremₛ js_order_zero_ambient_filter_complete_l
    {ω μ U P A : M.Domain}
    (ambient : Js_order_zero_ambient_filter_d μ U P A)
    (hω : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (baseComplete : Cc_d ω μ U) :
    Cc_d ω μ A := by
  intro F hF
  obtain_dep ⟨G, v, hG, _, hv, point⟩ :=
    js_order_zero_ambient_filter_point_l Z ambient hω dc baseComplete hF
  exact ⟨v, hv, point⟩

theoremₛ js_collapsing_selected_order_zero_background_stage_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode P : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K Q R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem Q X ∧
      Source_d X point Q ∧ M.IsLimitOrdinal point)
    (hP : M.IsPowerSetOf P point)
    (baseComplete : Cc_d ω point measureCode)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) :
    ∃ A, Js_order_zero_ambient_filter_d point measureCode P A ∧
      ∃ E c G p C T, Js_order_zero_stage_d Z point measureCode X E c G p C T := by
  obtain_dep ⟨K, Q, R, owner, hQ, sourcePower, lim⟩ := fullSource
  obtain_dep ⟨_, _, _, _, _, measure, _⟩ := selected
  obtain_dep ⟨ultra, _, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hQ sourcePower measure
  obtain_dep ⟨A, ambient⟩ :=
    js_order_zero_ambient_filter_exists_l Z hP ultra.base ultra.proper
  have complete : Cc_d ω point A :=
    js_order_zero_ambient_filter_complete_l Z ambient owner.omega dc baseComplete
  obtain_dep ⟨E, c, G, p, C, T, stage⟩ :=
    js_order_zero_stage_wf_l Z owner measure.1 ultra dc ambient.filter complete
      ambient.extension
  exact ⟨A, ambient, E, c, G, p, C, T, stage⟩

theoremₛ js_collapsing_selected_order_zero_background_collapse_iso_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode P : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K Q R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem Q X ∧
      Source_d X point Q ∧ M.IsLimitOrdinal point)
    (hP : M.IsPowerSetOf P point)
    (baseComplete : Cc_d ω point measureCode)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) :
    ∃ A, Js_order_zero_ambient_filter_d point measureCode P A ∧
      ∃ E c G p C T, Js_order_zero_stage_d Z point measureCode X E c G p C T ∧
        ∃ Y F, Wc_iso_d C T Y F := by
  obtain_dep ⟨A, ambient, E, c, G, p, C, T, stage⟩ :=
    js_collapsing_selected_order_zero_background_stage_l Z selected fullSource hP
      baseComplete dc
  obtain_dep ⟨K, Q, R, owner, hQ, sourcePower, lim⟩ := fullSource
  obtain_dep ⟨_, _, _, _, _, measure, _⟩ := selected
  obtain_dep ⟨ultra, _, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hQ sourcePower measure
  obtain_dep ⟨Y, F, iso⟩ :=
    js_order_zero_stage_collapse_iso_l Z owner measure.1 stage ultra
  exact ⟨A, ambient, E, c, G, p, C, T, stage, Y, F, iso⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
