import Conjectures.GeneralizedRamanujan.ExcursionWordRealization.WordRealization
import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords

open ResearchSupport.Defs.Ramanujan.C3

/-- EDGE II Appendix A.1, IV C3. Representation input to the excursion construction. -/
theorem Conjectures.GeneralizedRamanujan.ExcursionWordRealization :
  (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] (Γ : Type) (G J : Subgroup Aˣ) (i : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J), ∃ (S : Submodule ℂ ((Fin i.arity → G) → ℂ)) (ρ : (Fin i.arity → G) →* Module.End ℂ S) (v : S) (l : Module.Dual ℂ S), FiniteDimensional ℂ S ∧ (∀ (w : S) (u : Module.Dual ℂ S), ∃ q : ResearchSupport.Defs.Ramanujan.C3.TuplePolynomial A i.arity, ∀ x : Fin i.arity → G, u (ρ x w) = ResearchSupport.Defs.Ramanujan.C3.tupleEval q (fun k => (x k).val)) ∧ (∀ a : G, a.val ∈ J → ρ (fun _ => a) v = v ∧ ∀ w, l (ρ (fun _ => a) w) = l w) ∧ ∀ x : Fin i.arity → G, l (ρ x v) = ResearchSupport.Defs.Ramanujan.C3.tupleEval i.test (fun k => (x k).val)) := by
  intro A _ _ _ Γ G J i
  let f := evalLegs G i.test
  exact ⟨translateSpan f, cyclicAction f, cyclicVector f, cyclicCovector f, word_realization i⟩
