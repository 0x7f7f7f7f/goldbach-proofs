import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Defs

open Finset S24
open scoped Classical
noncomputable section
namespace OP

/- A missing integer forces a single rectangular discrepancy, at one of
   the first four valuations of a small prime, or at unit dilation. -/
def Win (P L Y n : ℕ) (w : ℝ) : Prop :=
  ∃ x y r p j : ℕ, x < L*Y ∧ y < L*Y ∧ 1 ≤ r ∧ r ≤ 4 ∧
    1 ≤ p ∧ p ≤ Y ∧ j < 4 ∧
    (P:ℝ)^2 * w ≤ |(err P L r n x y p j).re|

def HasWitness : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/24 →
    ∃ (L : ℕ) (c : ℝ) (P₀ : ℕ), 1 ≤ L ∧ 6*577 ∣ L ∧ 0 < c ∧
      ∀ P : ℕ, P₀ ≤ P → 1 ≤ P →
        ∃ Y : ℕ, 1 ≤ Y ∧ (Y:ℝ) ≤ (P:ℝ)^(3*δ) ∧
          ∀ n ∈ band P, Win P L Y n (c/(P:ℝ)^(4*δ))

end OP
end
