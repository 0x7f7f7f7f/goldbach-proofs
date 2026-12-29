import Conjectures.YesMetaSetTheory.JensenSteelAmbientCofinalityOfShortestSourceDomain.Support.StackSourceAmbientCofinality
import Conjectures.YesMetaSetTheory.JensenSteelAmbientCofinalityOfShortestSourceDomain.Support.StackSourceRecordEnumeration

open YesMetaZFC.SetTheory.InnerModel.NoWoodin

theorem Conjectures.YesMetaSetTheory.JensenSteelAmbientCofinalityOfShortestSourceDomain :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c X R η τ : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R)
    (hη : M.mem η X) (ambient : M.IsCofinality I τ η),
    let CofinalGraph := fun (d f : M.Domain) =>
      YesMetaZFC.SetTheory.InnerModel.Fn0_d d η f ∧
        ∀ b, M.mem b η → ∃ i, M.mem i d ∧ ∃ y, M.mem y η ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y f ∧ M.mem b y
    ∃ μ f, M.mem μ X ∧ M.mem f X ∧ CofinalGraph μ f ∧
      (∀ d g, M.mem d μ → M.mem g X → ¬ CofinalGraph d g) ∧
      M.IsCofinality I τ μ ∧
      ∃ D ν g, M.mem D X ∧ M.MemberSubset D μ ∧ M.mem ν X ∧
        M.IsCofinalOrdinalSequence I g ν η := by
  intro M Z I ω c X R η τ hω hX hm theory hη ambient CofinalGraph
  obtain ⟨_, ambientSequence⟩ := ambient.hasCofinalSequence
  obtain ⟨μ, cf⟩ := js_source_internal_cofinality_l Z hω hX hm theory hη ambientSequence.isLimitOrdinal
  obtain ⟨f, hf, graph⟩ := cf.cofinal
  have same := js_source_shortest_domain_has_ambient_cofinality_l Z hω hX hm theory hη cf ambient
  obtain ⟨D, ν, _, g, hD, sub, _, _, seq, _, hν⟩ :=
    js_source_record_enumeration_exists_l Z hω hX hm theory cf.limit cf.ordinal cf.member hf hη graph
  exact ⟨μ, f, cf.member, hf, graph, cf.least, same, D, ν, g, hD, sub, hν, seq⟩
