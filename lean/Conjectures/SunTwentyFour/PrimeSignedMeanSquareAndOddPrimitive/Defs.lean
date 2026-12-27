import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

/- Odd primitivity and the common-divisor subrectangles.
   We use S24 from the prior exceptional set estimate by allezgavin. -/
open Finset S24
open scoped Classical BigOperators
noncomputable section
namespace OP

def Free (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ n)

def Rep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)

def missing (X : ℕ) := (Icc 1 X).filter fun n => Free n ∧ ¬ Rep n
def band (P : ℕ) := (missing (top P)).filter fun n => 128*P^4 ≤ n

def mass (m : ℕ) : ℝ := ∑ d ∈ m.divisors, chi d

def goodHead (P L n r : ℕ) (z : Head) : Prop :=
  let y := n - F0 z.1 z.2
  let m := y / r
  F0 z.1 z.2 ≤ n ∧ y = r*m ∧ 78*P^4 ≤ y ∧ y ≤ 1024*P^4 ∧
    0 < m ∧ m % 4 = 1 ∧ m.Coprime L

def amount (r n : ℕ) (z : Head) : ℝ := mass ((n - F0 z.1 z.2) / r)
def divBox (B : Finset Head) (p : ℕ) := B.filter fun z => p ∣ z.1 ∧ p ∣ z.2
def err (P L r n x y p j : ℕ) : ℂ :=
  ∑ z ∈ rect (L*p) x y P P, dilErr P L (L*p) r (p^j) n z

end OP
end
