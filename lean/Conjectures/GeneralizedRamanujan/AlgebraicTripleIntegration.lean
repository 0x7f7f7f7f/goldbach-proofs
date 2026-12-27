import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.AlgebraicIntegration

theorem Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration :
  (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (E H F : Module.End ℂ V),
    (∀ v, E (F v) = F (E v) + H v) →
    (∀ v, E (H v) = H (E v) - (2 : ℂ) • E v) →
    (∀ v, H (F v) = F (H v) - (2 : ℂ) • F v) →
    ∃ (n : ℕ) (ρ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Module.End ℂ V),
      2 ≤ n ∧ E ^ n = 0 ∧ F ^ n = 0 ∧
      (∀ t : ℂ, ρ (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t) =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • E^k) ∧
      (∀ t : ℂ, ρ (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t) =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • F^k) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
        ∀ g, l (ρ g v) = MvPolynomial.eval (fun i => g.val i.1 i.2) p) := by
  intro V _ _ _ E H F
  exact ResearchSupport.Defs.Ramanujan.Integration.algebraicIntegration E H F
