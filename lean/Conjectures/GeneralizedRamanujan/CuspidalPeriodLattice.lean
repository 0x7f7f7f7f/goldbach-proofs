import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Cover

theorem Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π → ∀ η : G.group.adelic →* ℂˣ, ResearchSupport.Defs.Ramanujan.C3.CenterNormalization k π η → ∃ L : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k, L.subgroup ≤ (ResearchSupport.Defs.Ramanujan.C3.twistAction π η).ker ∧ DiscreteTopology ↥((G.group.diagonal k).range ⊔ L.subgroup)) := by
  intro F k _ _ _ _ _ n G V _ _ π _ η hn
  exact GRPeriods.lattice_of_cover G k π (GRPeriods.covered G k) η hn
