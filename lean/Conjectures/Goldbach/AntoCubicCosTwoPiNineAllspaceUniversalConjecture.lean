import Mathlib
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.Decomposition
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SignedBound
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TotalBound
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MiddleArcs

/-!
Every integral triple is a sum of two triples of prime absolute norm in
the cubic ring with t³ = 3t + 1. For nonzero targets the signed lower
estimate meets the strict spectral bound obtained from three directions
of unit averaging and a product of two prime samples.

This proof shares its low and middle estimates with the discriminant
169 development by dhw1225. The modules credit the verified sources
used here, including Seven by @zhengjieji (108bb05fa) and Twenty by
quietsmile (d6fe13e96), both under Apache-2.0.
-/

theorem Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture : (by
  classical
  exact
    let nm81 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 + 6 * a ^ 2 * c - 3 * a * b ^ 2 - 3 * a * b * c + 9 * a * c ^ 2 + b ^ 3 - 3 * b * c ^ 2 + c ^ 3
    ∀ u v w : ℤ,
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
        (nm81 a₁ b₁ c₁).natAbs.Prime ∧ (nm81 a₂ b₂ c₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w) := by
  refine Cubic81.frozen_iff.mpr ?_
  refine Cubic81.Supply.representation ?_ ?_
  · intro t z r hz
    apply Cubic81.Blend.lower r hz
    intro b C η θ hb _ hη hθ hsmall hsep
    exact Cubic81.Low.signed hb hη.1 hθ hsmall hsep hz
  · intro t z r hz
    exact r.upper_result hz (Cubic81.Sparse.goal r)
