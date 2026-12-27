import Mathlib
import Conjectures.Goldbach.AgocHighdegZzetaSixteenRamifiedTwoParityLock
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup088

-- SPDX-License-Identifier: Apache-2.0

/-!
# Even classes in the sixteenth cyclotomic ring

The parity condition gives admissibility at the ramified prime. For a nonzero
class the representation argument combines three directions of units, a
finite family of translates, and sieve bounds applied to the same prime
weights. The zero class has a separate direct representation.

The development builds on the Goldbach mini-fleet conductor 16 work and the
Goldbach proof community's conductor 7, 9 and 20 arguments. Source credits
and Apache 2.0 notices are retained in the accompanying modules. The final
stages prove the uniform local estimates, choose simultaneous parameters,
and transfer the representation back through the cyclotomic isomorphism.
-/

theorem Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    ∀ a : Fin 8 → ℤ,
      Even (∑ k : Fin 8, a k) →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mk16 a) := by
  intro I mk16 a ha
  exact Sixteen.Front.Bridge.Rates.even_vector a ha
