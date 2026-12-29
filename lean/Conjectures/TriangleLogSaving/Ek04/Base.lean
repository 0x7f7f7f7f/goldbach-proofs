import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
Finite averages for a packing of weighted four-cycles.
The value at zero is excluded from divisor counts.
-/
open Finset
open scoped BigOperators

noncomputable section
namespace EK04

variable {P : ℕ} [Fact P.Prime]

def mass (D : Finset ℕ) : ℝ := ∑ t ∈ D, (t : ℝ)⁻¹

def mults (D : Finset ℕ) (x : ZMod P) : ℝ :=
  ∑ t ∈ D, if x.val ≠ 0 ∧ t ∣ x.val then (1 : ℝ) else 0

def coeff (f : ZMod P → ℝ) (i : ZMod P) : ℂ :=
  𝔼 x : ZMod P, (f x : ℂ) * ZMod.stdAddChar (-(x*i))

def kernel (Z : ℕ) (y : ZMod P) : ℝ :=
  ‖∑ j ∈ range Z, ZMod.stdAddChar ((j : ZMod P) * y)‖ ^ 2 / (Z : ℝ)

def form (H K : ZMod P → ℝ) (z x y : ZMod P) : ℝ :=
  H (3*x + (z-1)*y) * K (2*x + z*y)

def box (ρ : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 x' : ZMod P,
    (𝔼 y : ZMod P, ρ y * A x y * A x' y) ^ 2

def count4 (F G : ZMod P → ℝ) (A : ZMod P → ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 y : ZMod P, F x * G y * A x y

end EK04
