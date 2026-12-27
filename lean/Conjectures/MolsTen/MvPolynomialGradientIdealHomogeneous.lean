import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.MvPolynomialGradientIdealHomogeneous : ∀ (ι R S : Type) [CommSemiring R] [CommSemiring S] (p : MvPolynomial ι R) (f : R →+* S), Ideal.map (MvPolynomial.map f) (Ideal.span (Set.range fun i => MvPolynomial.pderiv i p)) = Ideal.span (Set.range fun i => MvPolynomial.pderiv i (MvPolynomial.map f p)) ∧ (∀ [Algebra R S] (x : ι → S), Ideal.map (MvPolynomial.aeval x) (Ideal.span (Set.range fun i => MvPolynomial.pderiv i p)) = Ideal.span (Set.range fun i => MvPolynomial.aeval x (MvPolynomial.pderiv i p))) ∧ ∀ d : ℕ, p.IsHomogeneous d → p ∈ MvPolynomial.idealOfVars ι R ^ d ∧ Ideal.span (Set.range fun i => MvPolynomial.pderiv i p) ≤ MvPolynomial.idealOfVars ι R ^ (d - 1) := by
  intro ι R S _ _ p f
  have hmem : ∀ (q : MvPolynomial ι R) (d : ℕ), q.IsHomogeneous d →
      q ∈ MvPolynomial.idealOfVars ι R ^ d := by
    intro q d hq
    rw [MvPolynomial.mem_pow_idealOfVars_iff]
    intro m hm
    rw [Finsupp.degree_eq_weight_one]
    exact (hq (MvPolynomial.mem_support_iff.mp hm)).symm.le
  refine ⟨?_, ?_, ?_⟩
  · simp only [Ideal.map_span, ← Set.range_comp', MvPolynomial.pderiv_map]
  · intro _ x
    rw [Ideal.map_span, ← Set.range_comp']
  · intro d hp
    refine ⟨hmem p d hp, ?_⟩
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem _ _ hp.pderiv
