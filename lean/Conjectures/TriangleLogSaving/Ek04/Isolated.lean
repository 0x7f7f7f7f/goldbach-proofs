import Conjectures.TriangleLogSaving.Ek04.Base
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace EK04

/-- A marked divisor b separated from every other divisor of g. -/
structure Isolated (R Y : ℕ) (σ : ℤ) (g b : ℕ) : Prop where
  pos : 0 < g
  small : g ≤ Y
  rough : ∀ p : ℕ, p.Prime → p ∣ g → R^20 < p
  dvd : b ∣ g
  sign : ArithmeticFunction.moebius b = σ
  sep : ∀ a : ℕ, a ∣ g → a ≤ R^10*b → b ≤ R^10*a → a = b

end EK04
