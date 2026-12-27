import Mathlib
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SignedBlocks
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SignedBound
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.MarkedBound

/-!
Every integral triple is a sum of two triples of prime absolute norm.
The low and middle estimates give the lower bound, and the high
estimate controls the remaining frequencies. The supply argument
also handles the zero target.

Individual modules credit the verified source developments used here,
including Seven by @zhengjieji (108bb05fa) and Twenty by quietsmile
(d6fe13e96), both under Apache-2.0.
-/

theorem Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture : (by
  classical
  exact
    let nm169 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 + a ^ 2 * b + 9 * a ^ 2 * c - 4 * a * b ^ 2 - 7 * a * b * c + 14 * a * c ^ 2 +
      b ^ 3 + b ^ 2 * c - 4 * b * c ^ 2 + c ^ 3
    ∀ u v w : ℤ,
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
        (nm169 a₁ b₁ c₁).natAbs.Prime ∧ (nm169 a₂ b₂ c₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w) := by
  refine Cubic169.frozen_iff.mpr ?_
  refine Cubic169.Supply.representation ?_ ?_
  · intro t z r hz
    apply Cubic169.Blend.lower r hz
    intro b C η θ hb _ hη hθ hsmall hsep
    exact Cubic169.Low.signed hb hη.1 hθ hsmall hsep hz
  · intro t z r hz
    exact r.upper_result hz
