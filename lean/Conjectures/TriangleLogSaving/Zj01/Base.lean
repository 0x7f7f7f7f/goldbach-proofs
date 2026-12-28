import Mathlib

open MeasureTheory
noncomputable section
namespace ZJ

def I₀ := Set.Icc (0:ℝ) 1
def L (z : ℂ) := Real.log ‖z‖
def D (a b z : ℂ) := (L (z+a)-L z)^2 + |L (z+a+b)-L (z+a)-L (z+b)+L z|
def H (r x : ℝ) : ℝ := (Real.log (1 + r / |x|))^2
def small (Z : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ (u s : ℝ), 0 < s →
    (∫ x in I₀, if |(Z x).re-u| ≤ s then (1:ℝ) else 0) ≤ M*s

end ZJ
