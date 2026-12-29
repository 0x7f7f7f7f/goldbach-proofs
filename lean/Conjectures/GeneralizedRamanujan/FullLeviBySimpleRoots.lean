import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Criterion

/- SPDX-License-Identifier: Apache-2.0
   Standard Levi criterion in arbitrary characteristic (EDGE IV C3).
   We prove the stronger assertion for every connected reductive
   subgroup containing the given torus. The argument studies the action
   on flags, proves the existence of integral coroots by specialization
   along a root, and recovers the group by its tangent space. Compare
   Milne, Algebraic Groups, 25.23, and Humphreys, Linear Algebraic Groups,
   Chapters VIII and IX. All local auxiliary files belong to this proof.
-/
theorem Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots : (by
  classical
  exact ∀ (K : Type) [Field K] [TopologicalSpace K] (n r : ℕ)
    (A : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi A r),
    S.G.group.geom ≤ S.L.geom ↔
      (∀ a b, ResearchSupport.Defs.Ramanujan.C3.SimpleWeight S.torus S.G.borel.geom a →
        ResearchSupport.Defs.Ramanujan.C3.CorootOf S.torus a b → ResearchSupport.Defs.Ramanujan.C3.Positive S.torus S.L.geom a)) := by
  intro K _ _ n r A S
  constructor
  · intro h a _ ha _
    exact FL.pos_mono S.torus (S.G.definedBorel.1.trans h) ha.1
  exact FL.full_of_simple S.G.reductive S.G.definedBorel S.reductive
    (S.inParabolic.trans S.inGroup) S.torus S.based S.contained
