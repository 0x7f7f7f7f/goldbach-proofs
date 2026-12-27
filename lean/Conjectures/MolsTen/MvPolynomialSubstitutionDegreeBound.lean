import Mathlib

theorem Conjectures.MolsTen.MvPolynomialSubstitutionDegreeBound : (∀ (ι R S : Type) [CommSemiring R] [CommSemiring S] (g : ι → Polynomial S) (n : ℕ), (∀ i, (g i).natDegree ≤ n) → ∀ p : MvPolynomial ι R, (∀ φ : R →+* S, (p.eval₂ (Polynomial.C.comp φ) g).natDegree ≤ p.totalDegree * n) ∧ ∀ [Algebra R S], (MvPolynomial.aeval g p).natDegree ≤ p.totalDegree * n) := by
  classical
  intro ι R S _ _ g n hg p
  have bound (φ : R →+* S) :
      (p.eval₂ (Polynomial.C.comp φ) g).natDegree ≤ p.totalDegree * n := by
    rw [MvPolynomial.eval₂_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    rw [RingHom.comp_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le d.support (fun i => g i ^ d i)).trans ?_
    calc
      _ ≤ ∑ i ∈ d.support, d i * n := by
        apply Finset.sum_le_sum
        intro i _
        exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))
      _ = (∑ i ∈ d.support, d i) * n := (Finset.sum_mul _ _ _).symm
      _ ≤ p.totalDegree * n := Nat.mul_le_mul_right n (MvPolynomial.le_totalDegree hd)
  refine ⟨bound, ?_⟩
  intro inst
  rw [MvPolynomial.aeval_def]
  exact bound (algebraMap R S)
