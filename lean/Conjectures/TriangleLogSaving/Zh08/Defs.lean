import Mathlib

open MeasureTheory Finset
noncomputable section
namespace MoveEight

variable {d : ℕ}

def B (d : ℕ) := Set.Icc (0 : Fin d → ℝ) 1
def phase (k : Fin d → ℤ) (x : Fin d → ℝ) :=
  Complex.exp (Complex.I * ((-2 * Real.pi * (∑ i, (k i : ℝ)*x i) : ℝ) : ℂ))
def four (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) :=
  ∫ x in B d, (f x : ℂ) * phase k x
def diff (f : (Fin d → ℝ) → ℝ) (p : Fin d) (u : ℝ) (x : Fin d → ℝ) :=
  (f (Function.update x p (x p + u)) - f x)^2
def cost (f : (Fin d → ℝ) → ℝ) (p : Fin d) (u : ℝ) :=
  ∫ x in B d, diff f p u x
def osc (k : ℤ) (u : ℝ) :=
  ‖Complex.exp (Complex.I * ((2 * Real.pi * (k:ℝ)*u : ℝ) : ℂ)) - 1‖^2
def good (f : (Fin d → ℝ) → ℝ) :=
  MemLp f 2 (volume.restrict (B d)) ∧
    ∀ x (n : Fin d → ℤ), f (x + fun i => (n i : ℝ)) = f x
end MoveEight
