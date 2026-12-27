import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Cover

theorem Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π → ∃ η : G.group.adelic →* ℂˣ, ResearchSupport.Defs.Ramanujan.C3.CenterNormalization k π η) := by
  intro F k _ _ _ _ _ n G V _ _ π hπ
  exact GRNormalization.normalization_of_cover G k π (GRNormalization.covered G k) hπ
