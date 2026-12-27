import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
namespace TriangleRv03

def high (K : ℕ) : Finset ℕ := (Finset.Ioc (K/2) K).filter Nat.Prime

def upperBlock (K : ℕ) (y τ : ℝ) (φ : ℕ → ℝ) (x : Fin (K+1) → ℝ) : ℂ :=
  ∑ r ∈ high K, 2 * Complex.cos
    (((2 * Real.pi * x (Fin.ofNat (K+1) r) + φ r : ℝ) : ℂ) +
     ((τ - y * Real.log r : ℝ) : ℂ) * Complex.I) / (Real.sqrt r : ℂ)

end TriangleRv03
end
