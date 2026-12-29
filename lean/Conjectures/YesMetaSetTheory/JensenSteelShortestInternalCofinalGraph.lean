import Conjectures.YesMetaSetTheory.JensenSteelShortestInternalCofinalGraph.Support.StackSourceInternalCofinality

theorem Conjectures.YesMetaSetTheory.JensenSteelShortestInternalCofinalGraph :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω c X R η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ YesMetaZFC.SetTheory.Pair_d M p a b)
    (hη : M.mem η X) (lim : M.IsLimitOrdinal η),
    let CofinalGraph := fun (d f : M.Domain) =>
      YesMetaZFC.SetTheory.InnerModel.Fn0_d d η f ∧
        ∀ b, M.mem b η → ∃ i, M.mem i d ∧ ∃ y, M.mem y η ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y f ∧ M.mem b y
    ∃ (κ : M.Domain) (hκ : M.mem κ X) (f : M.Domain),
      M.mem f X ∧ CofinalGraph κ f ∧
      (∀ d g, M.mem d κ → M.mem g X → ¬ CofinalGraph d g) ∧
      (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).IsCardinal
        (YesMetaZFC.SetTheory.Internal.rt_pair_l hX nx Z.1 pair) ⟨κ, hκ⟩ := by
  intro M Z I ω c X R η hω hX hm theory nx pair hη lim CofinalGraph
  obtain ⟨κ, hκ, cf, cardinal⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_source_shortest_internal_cofinality_cardinal_l
      Z hω hX hm theory nx pair hη lim
  obtain ⟨f, hf, graph⟩ := cf.cofinal
  exact ⟨κ, hκ, f, hf, graph, cf.least, cardinal⟩
