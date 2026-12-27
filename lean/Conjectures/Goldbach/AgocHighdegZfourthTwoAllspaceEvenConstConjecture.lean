import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.TotalBound
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.SignedBound

import Mathlib

theorem Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 4 - Polynomial.C 2}
    let mkQ : ℤ → ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c d =>
      Ideal.Quotient.mk I
        (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3)
    ∀ a b c d : ℤ,
      Even a →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mkQ a b c d) := by
  classical
  intro I mkQ a b c d he
  refine Qrt2.Field.quotient_hit (a:=a) (b:=b) (c:=c) (d:=d) ?_
  refine Qrt2.Supply.representation ?_ ?_ (a,b,c,d) he
  · intro t z r hz
    apply Qrt2.Blend.lower r hz
    intro b C η θ hb _ hη hθ hs he
    exact Qrt2.Low.signed hb hη.1 hθ hs he hz
  · intro t z r hz
    exact Qrt2.Fejer.Root.upper_result r hz (Qrt2.Sparse.all_middle_arcs r)
