import Mathlib
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Conclusion

theorem Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture : (by
  classical
  exact
    let I₉ : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1}
    ∀ z : Polynomial ℤ ⧸ I₉,
      ∃ p q : Polynomial ℤ ⧸ I₉, Prime p ∧ Prime q ∧ p + q = z) := by
  exact NineCM.hit_quotient NineCM.Matching.representation
