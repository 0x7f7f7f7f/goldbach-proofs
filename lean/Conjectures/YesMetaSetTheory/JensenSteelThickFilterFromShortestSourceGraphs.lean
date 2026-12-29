import Conjectures.YesMetaSetTheory.JensenSteelThickFilterFromShortestSourceGraphs.Support.StackThicknessShortestGraphs

open YesMetaZFC.SetTheory.InnerModel.NoWoodin

theorem Conjectures.YesMetaSetTheory.JensenSteelThickFilterFromShortestSourceGraphs :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Ω δ κ κsource K X R c τ critical : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κsource K X R)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (hcf : M.IsCofinality I κ δ)
    (regular : M.IsRegularCardinal I τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (forbidden : ∀ μ, M.mem μ critical → ¬ M.IsCofinality I τ μ),
    let CofinalGraph := fun (d η s : M.Domain) =>
      YesMetaZFC.SetTheory.InnerModel.Fn0_d d η s ∧
        ∀ b, M.mem b η → ∃ i, M.mem i d ∧ ∃ y, M.mem y η ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y s ∧ M.mem b y
    let Club := fun Q =>
      M.MemberSubset Q δ ∧ YesMetaZFC.SetTheory.Ideal.Oc_unbounded_d δ Q ∧
      ∀ η, M.mem η δ → M.IsCofinality I τ η →
        YesMetaZFC.SetTheory.Ideal.Oc_acc_d Q η → M.mem η Q
    ∃ A F,
      (∀ η, M.mem η A ↔ M.mem η δ ∧ M.IsLimitOrdinal η ∧
        ∃ μ, M.mem μ X ∧ M.IsOrdinal μ ∧ ¬ M.mem μ critical ∧
          (∃ s, M.mem s X ∧ CofinalGraph μ η s) ∧
          ∀ d, M.mem d μ → ∀ s, M.mem s X → ¬ CofinalGraph d η s) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, (Club Q ∧ M.MemberSubset Q A) ∧ M.MemberSubset Q B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Club Q ∧ M.MemberSubset Q B) ∧
      YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) X F ∧
      YesMetaZFC.SetTheory.FilterZF.Proper_d (ℳ := M) F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ed_complete_d Ω X F := by
  intro M C Z I ω Ω δ κ κsource K X R c τ critical source mx hcf regular
    ωΩ τΩ Ωκ inside forbidden CofinalGraph Club
  exact js_thick_filter_of_shortest_source_graphs_l C source mx hcf regular
    ωΩ τΩ Ωκ inside forbidden
