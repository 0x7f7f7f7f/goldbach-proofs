import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps


theorem Conjectures.GeneralizedRamanujan.LeviParameterTransport :
  (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (L B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (i : L.G ≤ B.G), L.J ≤ B.J → (∀ (w : W) (x : L.G), L.proj x = L.action w → B.proj (Subgroup.inclusion i x) = B.action w) → ∃ f : ResearchSupport.Defs.Ramanujan.C3.LocalWD D L → ResearchSupport.Defs.Ramanujan.C3.LocalWD D B, (∀ P, (f P).N = P.N ∧ ∀ w, (f P).r w = Subgroup.inclusion i (P.r w)) ∧ (∀ P, ResearchSupport.Defs.Ramanujan.C3.PureZero P → ResearchSupport.Defs.Ramanujan.C3.PureZero (f P)) ∧ (∀ P Q, ResearchSupport.Defs.Ramanujan.C3.Matches P Q → ResearchSupport.Defs.Ramanujan.C3.Matches (f P) (f Q)) ∧ ∀ (P Q R S : ResearchSupport.Defs.Ramanujan.C3.LocalWD D L) (z : W → (Module.End ℂ V)ˣ), (∀ w g, g ∈ B.J → Commute g (z w)) → (R.N = P.N ∧ ∀ w, (R.r w).val = z w * (P.r w).val) → (S.N = Q.N ∧ ∀ w, (S.r w).val = z w * (Q.r w).val) → (ResearchSupport.Defs.Ramanujan.C3.Matches (f R) (f S) ↔ ResearchSupport.Defs.Ramanujan.C3.Matches (f P) (f Q))) := by
  intro W V _ _ _ _ D L B i hJ hproj
  let h : ResearchSupport.Defs.Ramanujan.C3.FrameInclusion L B := ⟨i,hJ,hproj⟩
  refine ⟨h.push, fun P => ⟨rfl,fun _ => rfl⟩,fun _ hp => h.preservesPureZero hp,
    fun _ _ hm => h.preservesMatches hm, ?_⟩
  intro P Q R S z hz hr hs
  exact ResearchSupport.Defs.Ramanujan.C3.cancelCentralTwist z hz hr hs
