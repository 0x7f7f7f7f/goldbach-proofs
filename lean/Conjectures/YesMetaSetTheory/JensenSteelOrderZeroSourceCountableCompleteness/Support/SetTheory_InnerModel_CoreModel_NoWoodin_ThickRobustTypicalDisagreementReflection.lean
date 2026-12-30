import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFunctionalSkolemTermCode

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

def Js_robust_disagreement_d
    (ω T K term d₀ d₁ b θ μ : M.Domain) : Prop :=
  M.mem θ b ∧ M.mem μ b ∧
    Js_gap_term_value_d V ω T K term μ d₀ θ ∧
    ¬ Js_gap_term_value_d V ω T K term μ d₁ θ

def Js_robust_disagreement_input_code_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term d₀ d₁ b : M.Domain) : Prop :=
  ∃ formula inputIndex, M.mem formula C ∧ M.mem inputIndex ω ∧
    ∀ f, M.IsSetFunctionFromTo I f ω J →
      ∀ μ g, M.mem μ X → Senv_update_d I f inputIndex μ g →
        (Satisfies_d I ω source formula g ↔
          ∃ θ, Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ)

def Js_robust_disagreement_output_code_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term d₀ d₁ b μ : M.Domain) : Prop :=
  ∃ formula outputIndex, M.mem formula C ∧ M.mem outputIndex ω ∧
    ∀ f, M.IsSetFunctionFromTo I f ω J →
      ∀ θ g, M.mem θ X → Senv_update_d I f outputIndex θ g →
        (Satisfies_d I ω source formula g ↔
          Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ)

theoremₛ js_gap_functional_term_choice_iff_row_l
    {ω source X R u C S T₀ D₀ K T term d p : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    (termMem : M.mem term T)
    {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X)
    (hp : KPair_d M p term (matrix.graph x)) :
    Ssk_choice_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u p y ↔
      ∃ p', Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term x d y p' := by
  have read (z : M.Domain) (hz : M.mem z X) :=
    js_gap_functional_term_source_read_l V hω sourceModel skolem matrix hx hz
  have rowIff := js_gap_functional_term_row_iff_l V hω sourceModel skolem matrix termMem hx hy
  obtain_dep ⟨w, hw, satW⟩ := matrix.total x hx
  constructor
  · rintro ⟨a, i, t, s, ht, hp', branch⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M matrix.label ht
    rcases branch with actual | ⟨absent, _⟩
    · exact rowIff.mpr ((read y hy).mp actual)
    · exact (absent ⟨w, hw, (read w hw).mpr satW⟩).elim
  · rintro ⟨p', row⟩
    obtain_dep ⟨_, _, s, zero, _, hs, hzero, hrows, _, hpair, hvalue⟩ := row
    have zeroEq : zero = matrix.zero := (ZFC.models_zf_l V).1.eq_of_same_members zero matrix.zero
      (fun a => ⟨fun ha => (hzero a ha).elim, fun ha => (matrix.zeroEmpty a ha).elim⟩)
    subst zero
    have graphEq : s = matrix.graph x := hs.1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1
      (matrix.graphFn x hx).1.1
      (fun i a => (hrows i a).trans (matrix.graphRows x hx i a).symm)
    subst s
    have eq : p' = p := kpair_unique_l M (ZFC.models_zf_l V).1 hpair hp
    subst p'
    exact skolem.select p y hvalue

theoremₛ js_robust_typical_disagreement_reflect_l
    {ω source X C J T K term d₀ d₁ b θ₀ μ₀ : M.Domain}
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (inputCode : Js_robust_disagreement_input_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b)
    (outputCode : ∀ μ, M.mem μ J →
      Js_robust_disagreement_output_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b μ)
    (f : M.Domain) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J)
    (hμ₀X : M.mem μ₀ X)
    (hdis₀ : Js_robust_disagreement_d V ω T K term d₀ d₁ b θ₀ μ₀) :
    ∃ θ μ, M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ := by
  obtain_dep ⟨inputFormula, inputIndex, hInputFormula, hInputIndex, inputDenotes⟩ := inputCode
  obtain_dep ⟨g, hg, _⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) hInputIndex hμ₀X
  have hgSat : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source inputFormula g :=
    (inputDenotes f hf μ₀ g hμ₀X hg).mpr ⟨θ₀, hdis₀⟩
  obtain_dep ⟨μ, h, hμJ, hUpdateμ, hSatμ⟩ :=
    tv inputFormula inputIndex f hInputFormula hInputIndex hf ⟨μ₀, g, hμ₀X, hg, hgSat⟩
  have hμX : M.mem μ X := hullSubset μ hμJ
  obtain_dep ⟨θ₀', hdis₀'⟩ :=
    (inputDenotes f hf μ h hμX hUpdateμ).mp hSatμ
  obtain_dep ⟨outputFormula, outputIndex, hOutputFormula, hOutputIndex, outputDenotes⟩ :=
    outputCode μ hμJ
  have hh : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω J :=
    hUpdateμ.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hf hInputIndex hμJ
  have hθ₀'X : M.mem θ₀' X := hbX θ₀' hdis₀'.1
  obtain_dep ⟨k, hk, _⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hh.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) hOutputIndex hθ₀'X
  have hkSat : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source outputFormula k :=
    (outputDenotes h hh θ₀' k hθ₀'X hk).mpr hdis₀'
  obtain_dep ⟨θ, l, hθJ, hUpdateθ, hSatθ⟩ :=
    tv outputFormula outputIndex h hOutputFormula hOutputIndex hh
      ⟨θ₀', k, hθ₀'X, hk, hkSat⟩
  have hθX : M.mem θ X := hullSubset θ hθJ
  have hdis : Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ :=
    (outputDenotes h hh θ l hθX hUpdateθ).mp hSatθ
  exact ⟨θ, μ, hθJ, hμJ, hdis⟩

theoremₛ js_robust_typical_disagreement_mem_def_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B ξ J b
      source C term d₀ d₁ θ₀ μ₀ D : M.Domain}
    (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d ξ J H) (hb : Rd_entry_d ξ b B)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (inputCode : Js_robust_disagreement_input_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b)
    (outputCode : ∀ μ, M.mem μ J →
      Js_robust_disagreement_output_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b μ)
    (f : M.Domain) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f ω J)
    (hμ₀X : M.mem μ₀ X)
    (hdis₀ : Js_robust_disagreement_d V ω T K term d₀ d₁ b θ₀ μ₀)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) :
    ∃ θ μ, M.mem θ D ∧ M.mem μ D ∧
      Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ := by
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_disagreement_reflect_l V tv hullSubset hbX inputCode outputCode
      f hf hμ₀X hdis₀
  have hθQ : M.mem θ Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJ hb hθJ hdis.1
  have hμQ : M.mem μ Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJ hb hμJ hdis.2.1
  have hbΩ : M.mem b Ω := (history.firstGaps ξ J b hJ hb).1
  have hθΩ : M.mem θ Ω := hΩ.transitive b hbΩ θ hdis.1
  have hμΩ : M.mem μ Ω := hΩ.transitive b hbΩ μ hdis.2.1
  exact ⟨θ, μ, (hD θ).mpr ⟨hθΩ, hθQ⟩, (hD μ).mpr ⟨hμΩ, hμQ⟩, hdis⟩

theoremₛ js_robust_typical_equal_colour_contradiction_l
    {ω S T K terms params Qparams rawQueries base D pairSpace colours ξ ν R
      n p θ μ qξ wξ wν term d₀ d₁ parameterRange : M.Domain}
    (hTerms : Fn0_d ω T terms)
    (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν R)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hξR : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ξ R colours)
    (hνR : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours)
    (hqξ : Rd_entry_d ξ qξ rawQueries)
    (hterm : Rd_entry_d n term terms)
    (hwξ : Rd_entry_d ξ wξ params)
    (hwν : Rd_entry_d ν wν params)
    (parameterRow : Fn0_d ω parameterRange wν)
    (hd₀ : Rd_entry_d n d₀ wξ)
    (hd₁ : Rd_entry_d n d₁ wν)
    (hθD : M.mem θ D) (hμD : M.mem μ D)
    (hpθμ : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ)
    (hvalue₀ : Js_gap_term_value_d V ω T K term μ d₀ θ)
    (hnot₁ : ¬ Js_gap_term_value_d V ω T K term μ d₁ θ) :
    False := by
  have hmem : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p R :=
    (js_robust_typical_colour_exact_readback_l V hTerms hPair hBase hColourRead
      hQuerySpec hξR hpθμ).mpr
        ⟨hθD, hμD, term, d₀, wξ, qξ, hqξ, hterm, hwξ, hd₀, hvalue₀⟩
  obtain_dep ⟨_, _, term', d', w', _, _, hterm', hw', hd', hvalue'⟩ :=
    (js_robust_typical_colour_exact_readback_l V hTerms hPair hBase hColourRead
      hQuerySpec hνR hpθμ).mp hmem
  have htermEq : term' = term :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).1.2 n term' term hterm' hterm
  have hwEq : w' = wν := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams).1.2 ν w' wν hw' hwν
  subst w'
  have hdEq : d' = d₁ := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) parameterRow).1.2 n d' d₁ hd' hd₁
  subst term'
  subst d'
  exact hnot₁ hvalue'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
