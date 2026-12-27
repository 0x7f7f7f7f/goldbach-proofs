import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.MvPolynomialDerivationChainRule : ∀ (ι R S M : Type) [Fintype ι] [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] (D : Derivation R S M) (x : ι → S) (p : MvPolynomial ι R), D (MvPolynomial.aeval x p) = ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i p) • D (x i) := by
  intro ι R S M _ _ _ _ _ _ _ _ D x p
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_X, hp, add_smul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.smul_sum, mul_smul]
