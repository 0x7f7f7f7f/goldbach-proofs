import Mathlib
import Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Decomposition
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SignedBound
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TotalBound
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MiddleArcs
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).

/-!
# The prime norm problem in ℤ[⁴√5]

All density estimates are in the maximal order with basis 1, t, φ, tφ,
where t⁴ = 5 and φ = (1+t²)/2. The suborder is enforced in the unit
orbit, residue graph and signed lower estimate. Above 2 we recover at
least one sixteenth of the ambient residue arcs for each eligible target.
Each admitted residue class has exactly the full ambient prime slice,
so the upper estimate applies unchanged.
-/

theorem Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture :
  (by
  classical
  exact
    let nmQ5 (a b c d : ℤ) : ℤ :=
      a ^ 4 - 20 * a ^ 2 * b * d - 10 * a ^ 2 * c ^ 2 + 20 * a * b ^ 2 * c + 100 * a * c * d ^ 2 -
      5 * b ^ 4 + 50 * b ^ 2 * d ^ 2 - 100 * b * c ^ 2 * d + 25 * c ^ 4 - 125 * d ^ 4
    ∀ u v w z : ℤ,
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
        (nmQ5 a₁ b₁ c₁ d₁).natAbs.Prime ∧ (nmQ5 a₂ b₂ c₂ d₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z) ↔ Even (u + v + w + z)) := by
  apply Quartic5.frozen
  apply Quartic5.Supply.representation
  · intro t z r hz
    apply Quartic5.Blend.lower r hz
    intro b C η θ hb _ hη hθ hsmall hsep
    exact Quartic5.Low.signed hb hη.1 hθ hsmall hsep hz
  · intro t z r hz
    exact r.upper_result hz (Quartic5.Sparse.goal r)
