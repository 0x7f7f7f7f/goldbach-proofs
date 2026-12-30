import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustStationaryLowTrace
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! # Diagonal closure for the decoder in Lemma 4.31

An internal decoder with an ordinal bound for each bounded function space
supplies regressive codes on a club of points of uncountable cofinality.
The least bounds and the tail family are obtained by internal formulas.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

set_predicate Js_robust_decoder_bounds_d / js_robust_decoder_bounds_m
    (ω decoder α b) in M :=
  ⟪∀ sequence, fn0_sat_l(ω, α, sequence) →
    ∃ code ∈ b, rd_entry0_sat_l(code, sequence, decoder)⟫

set_predicate Js_robust_decoder_tail_d / js_robust_decoder_tail_m
    (bounds κ α C) in M :=
  ⟪∃ b ∈ κ, rd_entry0_sat_l(α, b, bounds) ∧
    ∀ ν, ν ∈ C ↔ ν ∈ κ ∧ b ∈ ν⟫

/-- Internal diagonal intersection supplies a decoder bound below each club
point for every ordinal below that point. -/
theoremₛ js_robust_decoder_closure_club_l
    {ω κ decoder : M.Domain}
    (hω : M.IsOmega ω) (ωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (localBounds : ∀ α, M.mem α κ → ∃ b, M.mem b κ ∧
      Js_robust_decoder_bounds_d ω decoder α b) :
    ∃ C, Oc_club_d κ C ∧
      ∀ ν α, M.mem ν C → M.mem α ν →
        ∃ b, M.mem b ν ∧ Js_robust_decoder_bounds_d ω decoder α b := by
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => decoder), fun _ => decoder⟩
  let φ : BinarySchema 2 := {
    code := closedₛ js_robust_decoder_bounds_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat α b : φ.denote ρ α b ↔ Js_robust_decoder_bounds_d ω decoder α b := by
    simp only [φ, schema_read, js_robust_decoder_bounds_sat_l (ZFC.models_zf_l V).1,
      Definitional.Term.eval_newest]
    rfl
  obtain_dep ⟨bounds, boundFn, readBounds⟩ :=
    zf_least_in_ordinal_l (ZFC.models_zf_l V) φ ρ hκ.isCardinal.1 (fun α hα => by
      obtain ⟨b, hb, spec⟩ := localBounds α hα
      exact ⟨b, hb, (sat α b).mpr spec⟩)
  obtainₛ Pκ, readP := ⟪𝒫(κ)⟫ via (ZFC.models_zf_l V)
  obtainₛ tails, tailFn, readTails :=
    ⟪α ∈ κ ↦ C ∈ Pκ | Js_robust_decoder_tail_d(bounds, κ, α, C)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro α hα
    obtain_dep ⟨b, hb, row⟩ := boundFn.2.1 α hα
    obtain_dep ⟨C, club, readC⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hκ.isLimitOrdinal hb
    exact ⟨C, ⟨b, hb, row, readC⟩⟩
  case unique =>
    intro α _ C D hC hD
    obtain ⟨b, _, row, readC⟩ := hC
    obtain ⟨c, _, row', readD⟩ := hD
    have e : b = c := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) boundFn).1.2 α b c row row'
    subst c
    exact (ZFC.models_zf_l V).1.eq_of_same_members C D fun ν => (readC ν).trans (readD ν).symm
  case bound =>
    intro _ C _ hC
    obtain ⟨_, _, _, readC⟩ := hC
    exact (readP C).mpr fun ν hν => ((readC ν).mp hν).1
  have tailClub α C (row : Rd_entry_d α C tails) : Oc_club_d κ C := by
    obtain ⟨_, b, hb, _, readC⟩ := (readTails α C).mp row
    obtain_dep ⟨D, club, readD⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hκ.isLimitOrdinal hb
    have e : D = C := (ZFC.models_zf_l V).1.eq_of_same_members D C fun ν => (readD ν).trans (readC ν).symm
    exact e ▸ club
  obtain_dep ⟨C, club, readC⟩ := oc_diagonal_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωκ hκ
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) tailFn) tailClub
  refine ⟨C, club, ?_⟩
  intro ν α hν hαν
  have hα := hκ.isCardinal.1.transitive ν (club.1.1 ν hν) α hαν
  obtain_dep ⟨D, _, row⟩ := tailFn.2.2 α hα
  obtain ⟨_, b, _, boundRow, readD⟩ := (readTails α D).mp row
  have hνD := ((readC ν).mp hν).2 α D hαν row
  exact ⟨b, ((readD ν).mp hνD).2, (sat α b).mp (readBounds α b boundRow).2.2⟩

/-- A countable sequence into a club point of uncountable cofinality has a
code below that point. This consumes the diagonal closure and the actual
bounded range, with all bounds computed inside the same universe. -/
theoremₛ js_robust_decoder_code_on_club_l
    {ω κ τ decoder : M.Domain}
    (hω : M.IsOmega ω) (ωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (ωτ : M.mem ω τ)
    (localBounds : ∀ α, M.mem α κ → ∃ b, M.mem b κ ∧
      Js_robust_decoder_bounds_d ω decoder α b) :
    ∃ D, Oc_club_d κ D ∧
      ∀ ν sequence, M.mem ν D → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν →
        Fn0_d ω ν sequence → ∃ code, M.mem code ν ∧ Rd_entry_d code sequence decoder := by
  obtain_dep ⟨D, club, closure⟩ := js_robust_decoder_closure_club_l V hω ωκ hκ localBounds
  refine ⟨D, club, ?_⟩
  intro ν sequence hν cf seq
  have seqFn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) seq
  obtainₛ R, readR := ⟪ranₛ(sequence)⟫ via seqFn
  obtain_dep ⟨b, hbν, upper⟩ :=
    (cf.range_bounded_of_domain_mem (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ωτ seqFn readR).exists_bound
  obtain_dep ⟨g, cofinal⟩ := cf.hasCofinalSequence
  obtain_dep ⟨α, hαν, hbα⟩ := cofinal.isLimitOrdinal.2.2 b hbν
  have boundedSeq : Fn0_d ω α sequence := seq.retarget_l (fun n y row => by
    rcases upper y ((readR y).mpr ⟨n, row⟩) with eq | hy
    · exact eq.symm ▸ hbα
    · exact (cofinal.isLimitOrdinal.1.mem hαν).transitive b hbα y hy)
  obtain_dep ⟨b', hb', bounds⟩ := closure ν α hν hαν
  obtain_dep ⟨code, hcode, readCode⟩ := bounds sequence boundedSeq
  exact ⟨code, cofinal.isLimitOrdinal.1.transitive b' hb' code hcode, readCode⟩

/-- Apply Lemma 4.31’s thinning to the internally produced closure club. -/
theoremₛ js_robust_bounded_sequence_thinning_l
    {ω κ τ Codes Q S values decoder : M.Domain}
    (hω : M.IsOmega ω) (ωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS : Oc_stationary_d κ S)
    (hcfS : ∀ ν, M.mem ν S → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν)
    (hvalues : Fn0_d S Q values) (hdecoder : Fn0_d Codes Q decoder)
    (seqBound : ∀ ν sequence, Rd_entry_d ν sequence values → Fn0_d ω ν sequence)
    (localBounds : ∀ α, M.mem α κ → ∃ b, M.mem b κ ∧
      Js_robust_decoder_bounds_d ω decoder α b) :
    ∃ D T code fibre graph,
      Oc_club_d κ D ∧ Oc_stationary_d κ T ∧ M.MemberSubset T S ∧ M.MemberSubset T D ∧
      M.mem code κ ∧ Oc_stationary_d κ fibre ∧ M.MemberSubset fibre T ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph T κ ∧
      (∀ ν candidate, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν candidate graph ↔
        M.mem ν T ∧ Js_robust_countable_least_code_d values decoder ν candidate) ∧
      (∀ ν, M.mem ν fibre → Rd_entry_d ν code graph) ∧
      (∀ ν ξ sequence sequence', M.mem ν fibre → M.mem ξ fibre →
        Rd_entry_d ν sequence values → Rd_entry_d ξ sequence' values →
        sequence = sequence') := by
  obtain_dep ⟨D, hD, codeCover⟩ :=
    js_robust_decoder_code_on_club_l V hω ωκ hκ ωτ localBounds
  obtainₛ T, readT := ⟪ν ∈ S | ν ∈ D⟫ via (ZFC.models_zf_l V)
  have hT : Oc_stationary_d κ T := by
    refine ⟨fun ν hν => hS.1 ν ((readT ν).mp hν).1, fun E hE => ?_⟩
    obtain_dep ⟨H, hH, both⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωκ hκ hD hE
    obtain_dep ⟨ν, hνS, hνH⟩ := hS.2 H hH
    exact ⟨ν, (readT ν).mpr ⟨hνS, ((both ν).mp hνH).1⟩, ((both ν).mp hνH).2⟩
  have hTS : M.MemberSubset T S := fun ν hν => ((readT ν).mp hν).1
  have hTD : M.MemberSubset T D := fun ν hν => ((readT ν).mp hν).2
  obtain_dep ⟨graph, hgraph, readGraph, decodeGraph⟩ :=
    js_robust_countable_sequence_code_graph_l V hκ hT.1 hTS hvalues hdecoder seqBound
      (fun ν sequence hν hνsequence hbound =>
        codeCover ν sequence (hTD ν hν) (hcfS ν (hTS ν hν)) hbound)
  have hgraph0 : Fn0_d T κ graph := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgraph
  obtain_dep ⟨J, hJ⟩ := ns_ideal_exists_l (ZFC.models_zf_l V) κ
  obtain_dep ⟨code, fibre, codeκ, hfibre, readFibre⟩ :=
    ns_normal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V hω ωκ hκ hJ T graph ((ns_pos_iff_stationary_l hJ T).mpr hT)
      hgraph0 (fun ν candidate _ hνcandidate => ((readGraph ν candidate).mp hνcandidate).2.1.1)
  refine ⟨D, T, code, fibre, graph, hD, hT, hTS, hTD, codeκ,
    (ns_pos_iff_stationary_l hJ fibre).mp hfibre,
    fun ν hν => ((readFibre ν).mp hν).1, hgraph, readGraph,
    fun ν hν => ((readFibre ν).mp hν).2, ?_⟩
  intro ν ξ sequence sequence' hν hξ hνsequence hξsequence'
  have hνrow := (readFibre ν).mp hν
  have hξrow := (readFibre ξ).mp hξ
  have pairEntry (x y f : M.Domain) : Rd_entry_d x y f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f := by
    let ρ : Env M 3 := ⟨fun i => [x, y, f].get i, fun _ => x⟩
    exact (rd_entry_sat_l (ZFC.models_zf_l V).1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ρ (.bound 0) (.bound 1) (.bound 2))
  have hνgraph := (pairEntry ν code graph).mp hνrow.2
  have hξgraph := (pairEntry ξ code graph).mp hξrow.2
  exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hdecoder).1.2 code sequence sequence'
    (decodeGraph ν code sequence hνgraph hνsequence)
    (decodeGraph ξ code sequence' hξgraph hξsequence')

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
