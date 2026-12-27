import Mathlib
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Decomposition
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SignedBound
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TotalBound
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.MiddleArcs

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

/-!
An integral quadruple is a sum of two elements of odd prime absolute norm
in ℤ[⁴√7] precisely when its coordinate sum is even. The forward implication
is reduction modulo the unique prime over two. For a nonzero target in the
other direction we combine the signed estimate and the strict upper bound.
The zero target has a direct witness.
-/

theorem Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture : (by
  classical
  exact
    let nmQ7 (a b c d : ℤ) : ℤ :=
      a ^ 4 - 28 * a ^ 2 * b * d - 14 * a ^ 2 * c ^ 2 + 28 * a * b ^ 2 * c + 196 * a * c * d ^ 2 -
      7 * b ^ 4 + 98 * b ^ 2 * d ^ 2 - 196 * b * c ^ 2 * d + 49 * c ^ 4 - 343 * d ^ 4
    ∀ u v w z : ℤ,
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
        3 ≤ (nmQ7 a₁ b₁ c₁ d₁).natAbs ∧ (nmQ7 a₁ b₁ c₁ d₁).natAbs.Prime ∧
        3 ≤ (nmQ7 a₂ b₂ c₂ d₂).natAbs ∧ (nmQ7 a₂ b₂ c₂ d₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z) ↔ Even (u + v + w + z)) := by
  refine Quartic7.frozen ?_
  refine Quartic7.Supply.representation ?_ ?_
  · intro t z r hz
    apply Quartic7.Blend.lower r hz
    intro b C η θ hb _ hη hθ hsmall hsep
    exact Quartic7.Low.signed hb hη.1 hθ hsmall hsep hz
  · intro t z r hz
    exact r.upper_result hz (Quartic7.Sparse.goal r)
