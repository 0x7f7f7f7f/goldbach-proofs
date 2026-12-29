import Conjectures.YesMetaSetTheory.JensenSteelThickFilterFromShortestSourceGraphs.Support.ThickLimitBasis
import Conjectures.YesMetaSetTheory.JensenSteelThickFilterFromShortestSourceGraphs.Support.StackSourceAmbientCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal LargeCardinal

universe u
variable {M : Structure.{u}}

set_predicate Js_source_shortest_allowed_d / js_source_shortest_allowed_m
    (X δ critical η) in M :=
  ⟪η ∈ δ ∧ Formula.satisfies_isLimitOrdinal_iff(η) ∧
    ∃ μ ∈ X, Formula.satisfies_isOrdinal_iff(μ) ∧ ¬ μ ∈ critical ∧
      (∃ s ∈ X, Js_cofinal_map_d(s, μ, η)) ∧
      ∀ d ∈ μ, ∀ s ∈ X, ¬ Js_cofinal_map_d(s, d, η)⟫

theoremₛ js_source_shortest_allowed_exists_l
    (Z : M.Models ZF) (X δ critical : M.Domain) :
    ∃ A, ∀ η, M.mem η A ↔ Js_source_shortest_allowed_d X δ critical η := by
  let φ : UnarySchema 3 := {
    code := closedₛ js_source_shortest_allowed_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 3 :=
    (((⟨Fin.elim0, fun _ => X⟩ : Env M 0).push X).push δ).push critical
  have read η : φ.denote ρ η ↔ Js_source_shortest_allowed_d X δ critical η :=
    readₛ js_source_shortest_allowed_sat_l Z.1 ..
  obtain ⟨A, spec⟩ := ZF.separation_exists_d Z φ ρ δ
  exact ⟨A, fun η => (spec η).trans
    ⟨fun ⟨_, h⟩ => (read η).mp h,
      fun h => ⟨h.1, (read η).mpr h⟩⟩⟩

theoremₛ js_source_tau_slice_subset_shortest_allowed_l
    (Z : M.Models ZF)
    {ω κ K X R c δ η τ critical : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (inside : M.MemberSubset δ X)
    (hηδ : M.mem η δ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η)
    (forbidden : ∀ μ, M.mem μ critical →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ) :
    Js_source_shortest_allowed_d X δ critical η := by
  have hηX : M.mem η X := inside η hηδ
  obtain ⟨_, sequence⟩ := ambient.hasCofinalSequence
  have limit : M.IsLimitOrdinal η := sequence.isLimitOrdinal
  obtain ⟨μ, cf⟩ := js_source_internal_cofinality_l Z source.omega
    source.transitive mx source.theory hηX limit
  have ambientμ := js_source_shortest_domain_has_ambient_cofinality_l Z
    source.omega source.transitive mx source.theory hηX cf ambient
  have avoid : ¬ M.mem μ critical := fun h => forbidden μ h ambientμ
  exact ⟨hηδ, limit, μ, cf.member, cf.ordinal, avoid, cf.cofinal,
    fun d hd s hs => cf.least d s hd hs⟩

section Filter

variable (C : M.Models ZFC)

theoremₛ js_thick_filter_of_shortest_source_graphs_l
    {ω Ω δ κ κsource K X R c τ critical : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω κsource K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R)
    (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (forbidden : ∀ μ, M.mem μ critical → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ μ) :
    ∃ A F, (∀ η, M.mem η A ↔ Js_source_shortest_allowed_d X δ critical η) ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) X F ∧ FilterZF.Proper_d (ℳ := M) F ∧
      Ed_complete_d Ω X F := by
  obtain ⟨A, allowed⟩ := js_source_shortest_allowed_exists_l (ZFC.models_zf_l C) X δ critical
  obtain ⟨f, cofinal⟩ := hcf.hasCofinalSequence
  have club := oc_self_club_l cofinal.isLimitOrdinal
  obtain ⟨T, trace, unbounded, closed⟩ :=
    tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hcf regular (Ωκ τ τΩ) club
  have subset : M.MemberSubset T δ := fun η hη => ((trace η).mp hη).1
  have onTrace η (hη : M.mem η T) : M.mem η A := by
    have hηδ : M.mem η δ := subset η hη
    have ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η := ((trace η).mp hη).2
    exact (allowed η).mpr (js_source_tau_slice_subset_shortest_allowed_l (ZFC.models_zf_l C)
      source mx inside hηδ ambient forbidden)
  have top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A X :=
    ⟨fun _ hx => hx, T, ⟨⟨subset, unbounded, closed⟩, onTrace⟩,
      fun η hη => inside η (subset η hη)⟩
  obtain ⟨F, spec, filter, proper, complete⟩ :=
    js_thick_filter_exists_l C source.omega hcf regular ωΩ τΩ Ωκ inside top
  refine ⟨A, F, allowed, spec, ?_, filter, proper, complete⟩
  have agree η (ηδ : M.mem η δ) (ηcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η) :
      M.mem η A ↔ M.mem η δ := by
    refine ⟨fun _ => ηδ, fun _ => ?_⟩
    exact onTrace η ((trace η).mpr ⟨ηδ, ηcf⟩)
  intro B
  refine (spec B).trans ((js_thick_same_tau_trace_l (ZFC.models_zf_l C) source.omega hcf regular
    (Ωκ ω ωΩ) (Ωκ τ τΩ) agree B).trans ?_)
  exact ⟨fun ⟨sub, Q, strong, QB⟩ => ⟨sub, Q, strong.1, QB⟩,
    fun ⟨sub, Q, hQ, QB⟩ => ⟨sub, Q, ⟨hQ, hQ.1⟩, QB⟩⟩

end Filter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
