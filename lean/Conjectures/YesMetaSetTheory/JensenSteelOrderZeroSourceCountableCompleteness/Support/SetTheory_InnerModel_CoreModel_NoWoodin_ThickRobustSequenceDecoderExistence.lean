import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustBoundedSequenceDecoder
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # An internal decoder for Lemma 4.31

The local function spaces cover the entire countable function space by
regularity. The internal small-union argument gives one injection into the
regular cardinal. Its inverse on its image decodes sequences, and regularity
bounds the codes of each individual local space.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_robust_sequence_decoder_from_power_bounds_l
    {ω Ω : M.Domain}
    (hω : M.IsOmega ω) (ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (powerBounds : ∀ α, M.mem α Ω → ∃ β space,
      M.mem β Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β space ∧
      ∀ sequence, M.mem sequence space ↔ Fn0_d ω α sequence) :
    ∃ sequences codes decoder,
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sequences ω Ω ∧ M.MemberSubset codes Ω ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) decoder codes sequences ∧
      ∀ α, M.mem α Ω → ∃ b, M.mem b Ω ∧
        Js_robust_decoder_bounds_d ω decoder α b := by
  obtain_dep ⟨sequences, hSequences⟩ := ZF.exists_functionSpace (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω
  have hOrd := hΩ.isCardinal.1
  have localToFull α sequence (hα : M.mem α Ω) (hF : Fn0_d ω α sequence) :
      M.mem sequence sequences := by
    apply (hSequences sequence).mpr
    exact fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (hF.retarget_l fun _ y row =>
      hOrd.transitive α hα y ((hF.bound_l row).2))
  let φ : BinarySchema 1 := {
    code := closedₛ (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 2) (.bound 1)) }
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have read α f : φ.denote ρ α f ↔ Fn0_d ω α f := by
    simp only [φ, schema_eval, Formula.satisfies_isFunctionFromTo_iff (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1]
    exact ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)), fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V))⟩
  obtainₛ square, hSquare := ⟪Ω × Ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ identity, hIdentity := ⟪idₛ(Ω)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hωSub : M.MemberSubset ω Ω := hOrd.transitive ω ωΩ
  obtainₛ inc, hInc := ⟪ω ↪ Ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via hωSub
  have infΩ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω := ⟨hΩ.isCardinal, inc, hInc⟩
  obtain_dep ⟨squareCode, hSquareCode⟩ :=
    ZF.infinite_product_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω infΩ ⟨identity, hIdentity.1⟩ ⟨identity, hIdentity.1⟩ hSquare
  have toSquare : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sequences square :=
    ZFC.cover_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ ⟨identity, hIdentity.1⟩ hSquare
      (fun α hα localSpace spec => by
        obtain_dep ⟨β, space, hβ, card, spaceSpec⟩ := powerBounds α hα
        have eq : localSpace = space := (ZFC.models_zf_l V).1.eq_of_same_members localSpace space fun f => by
          rw [spec, spaceSpec, read]
          exact ⟨And.right, fun hf => ⟨localToFull α f hα hf, hf⟩⟩
        subst localSpace
        obtain_dep ⟨number, hNumber⟩ := card.2
        obtain_dep ⟨toβ, hToβ⟩ := ZF.exists_inverseBijection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hNumber
        have βSub : M.MemberSubset β Ω := hOrd.transitive β hβ
        obtainₛ incβ, hIncβ := ⟪β ↪ Ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via βSub
        exact ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hToβ.1 hIncβ)
      (fun f hf => by
        have hF := (hSequences f).mp hf
        obtainₛ R, hR := ⟪ranₛ(f)⟫ via hF
        obtain_dep ⟨b, hb, upper⟩ :=
          (hΩ.range_bounded_of_domain_mem (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ωΩ hF hR).exists_bound
        obtain_dep ⟨α, hα, hbα⟩ := hΩ.isLimitOrdinal.2.2 b hb
        refine ⟨α, hα, (read α f).mpr ?_⟩
        exact (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hF).retarget_l fun i y row => by
          rcases upper y ((hR y).mpr ⟨i, row⟩) with eq | hy
          · exact eq.symm ▸ hbα
          · exact (hOrd.mem hα).transitive b hbα y hy)
  obtain_dep ⟨f, hf⟩ := toSquare
  obtain_dep ⟨encode, hEncode⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hf hSquareCode
  obtainₛ codes, hCodes := ⟪ranₛ(encode)⟫ via hEncode.1
  have codesSub : M.MemberSubset codes Ω := by
    intro c hc
    obtain_dep ⟨seq, row⟩ := (hCodes c).mp hc
    exact hEncode.1.output_mem_of_pairMember row
  have hEncodeOnCodes : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) encode sequences codes := by
    refine ⟨⟨⟨hEncode.1.1, hEncode.1.2.1, ?_⟩, hEncode.2⟩, ?_⟩
    · intro seq hs
      obtain_dep ⟨c, _, row⟩ := hEncode.1.2.2 seq hs
      exact ⟨c, (hCodes c).mpr ⟨seq, row⟩, row⟩
    · intro c hc
      obtain_dep ⟨seq, row⟩ := (hCodes c).mp hc
      exact ⟨seq, hEncode.1.input_mem_of_pairMember row, row⟩
  obtain_dep ⟨decoder, hDecoder, inverse⟩ :=
    ZF.exists_inverseBijectionWithPairs (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hEncodeOnCodes
  refine ⟨sequences, codes, decoder, hSequences, codesSub, hDecoder, ?_⟩
  intro α hα
  obtain_dep ⟨β, space, hβ, card, spaceSpec⟩ := powerBounds α hα
  obtain_dep ⟨number, hNumber⟩ := card.2
  have hNumFull : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) number β sequences := by
    refine ⟨hNumber.1.1.1, hNumber.1.1.2.1, ?_⟩
    intro i hi
    obtain_dep ⟨seq, hs, row⟩ := hNumber.1.1.2.2 i hi
    exact ⟨seq, localToFull α seq hα ((spaceSpec seq).mp hs), row⟩
  obtain_dep ⟨localCodes, hLocalCodes, compose⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hNumFull hEncode.1
  obtainₛ R, hR := ⟪ranₛ(localCodes)⟫ via hLocalCodes
  obtain_dep ⟨a, ha, upper⟩ :=
    (hΩ.range_bounded_of_domain_mem (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hβ hLocalCodes hR).exists_bound
  obtain_dep ⟨b, hb, hab⟩ := hΩ.isLimitOrdinal.2.2 a ha
  refine ⟨b, hb, ?_⟩
  intro seq hs
  obtain_dep ⟨i, hi, row⟩ := hNumber.2 seq ((spaceSpec seq).mpr hs)
  obtain_dep ⟨c, _, hCode⟩ := hEncode.1.2.2 seq (localToFull α seq hα hs)
  have hLocal := (compose i c).mpr ⟨hi, seq, row, hCode⟩
  have hcb : M.mem c b := by
    rcases upper c ((hR c).mpr ⟨i, hLocal⟩) with eq | hc
    · exact eq.symm ▸ hab
    · exact (hOrd.mem hb).transitive a hab c hc
  exact ⟨c, hcb, (inverse c seq).mpr hCode⟩

theoremₛ js_robust_bounded_sequence_thinning_from_power_bounds_l
    {ω κ τ Q S values : M.Domain}
    (hω : M.IsOmega ω) (ωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS : Oc_stationary_d κ S)
    (hcfS : ∀ ν, M.mem ν S → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν)
    (hvalues : Fn0_d S Q values)
    (seqBound : ∀ ν sequence, Rd_entry_d ν sequence values → Fn0_d ω ν sequence)
    (powerBounds : ∀ α, M.mem α κ → ∃ β space,
      M.mem β κ ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) β space ∧
      ∀ sequence, M.mem sequence space ↔ Fn0_d ω α sequence) :
    ∃ decoder D T code fibre graph,
      Oc_club_d κ D ∧ Oc_stationary_d κ T ∧ M.MemberSubset T S ∧ M.MemberSubset T D ∧
      M.mem code κ ∧ Oc_stationary_d κ fibre ∧ M.MemberSubset fibre T ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph T κ ∧
      (∀ ν candidate, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν candidate graph ↔
        M.mem ν T ∧ Js_robust_countable_least_code_d values decoder ν candidate) ∧
      (∀ ν, M.mem ν fibre → Rd_entry_d ν code graph) ∧
      (∀ ν ξ sequence sequence', M.mem ν fibre → M.mem ξ fibre →
        Rd_entry_d ν sequence values → Rd_entry_d ξ sequence' values →
        sequence = sequence') := by
  obtain_dep ⟨sequences, codes, decoder, hSeq, _, hDecoder, bounds⟩ :=
    js_robust_sequence_decoder_from_power_bounds_l V hω ωκ hκ powerBounds
  have hValuesFull : Fn0_d S sequences values :=
    hvalues.retarget_l fun ν seq row => (hSeq seq).mpr
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ((seqBound ν seq row).retarget_l fun i y h =>
        hκ.isCardinal.1.transitive ν (hS.1 ν ((hvalues.bound_l row).1)) y
          (((seqBound ν seq row).bound_l h).2)))
  exact ⟨decoder, js_robust_bounded_sequence_thinning_l V hω ωκ hκ hτ ωτ
    hS hcfS hValuesFull (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hDecoder.1.1) seqBound bounds⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
