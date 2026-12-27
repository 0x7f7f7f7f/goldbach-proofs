import Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient.LegTransport
import Conjectures.GeneralizedRamanujan.ExcursionWordRealization

open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.WordComparison

/-- EDGE II Appendix A.1, IV C3. Cyclic quotient and the comparison of realizations. -/
theorem Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient :
  (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] (Γ : Type) (G J : Subgroup Aˣ) (i : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : (Fin i.arity → G) →* Module.End ℂ V) (v : V) (l : Module.Dual ℂ V), let f := ResearchSupport.Defs.Ramanujan.C3.evalLegs G i.test; (∀ a, l (ρ a v) = f a) → Module.finrank ℂ (ResearchSupport.Defs.Ramanujan.C3.translateSpan f) ≤ Module.finrank ℂ V ∧ ∃ (W : Submodule ℂ V) (τ : (Fin i.arity → G) →* Module.End ℂ W) (w : W) (q : W →ₗ[ℂ] ResearchSupport.Defs.Ramanujan.C3.translateSpan f), W = Submodule.span ℂ (Set.range fun a => ρ a v) ∧ (∀ a u, (τ a u).val = ρ a u.val) ∧ w.val = v ∧ Function.Surjective q ∧ (∀ a u, q (τ a u) = ResearchSupport.Defs.Ramanujan.C3.cyclicAction f a (q u)) ∧ q w = ResearchSupport.Defs.Ramanujan.C3.cyclicVector f ∧ (ResearchSupport.Defs.Ramanujan.C3.cyclicCovector f).comp q = l.comp W.subtype) := by
  intro A _ _ _ Γ G J i V _ _ _ ρ v l f h
  exact ⟨dimension_minimal ρ v l h, orbitSpace ρ v, orbitAction ρ v, origin ρ v,
    toCanonical ρ v l h, rfl, fun _ _ => rfl, rfl, canonical_surjective ρ v l h,
    intertwines ρ v l h, preserves_origin ρ v l h, preserves_evaluation ρ v l h⟩
