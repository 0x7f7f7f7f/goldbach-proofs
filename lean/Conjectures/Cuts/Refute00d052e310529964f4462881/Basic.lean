import Conjectures.TriangleLogSaving.Zd04.Cardinal

/- Perturbing the half-log grid. We use the positive, even
   eigenspace of the Fourier transform with the 2π normalization. -/
noncomputable section
open MeasureTheory Set HalfLog
open scoped Real FourierTransform ContDiff Classical
namespace Mesh

def sums (g : ℝ → ℂ) (x : ℝ) : ℝ := ∑' n : ℕ, (g (((n:ℝ)+1)*x)).re

def logSum (g : ℝ → ℂ) (r : ℝ) : ℝ := Real.exp (r/2) * sums g (Real.exp r)

structure SelfDual (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  decay : ∀ j k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
    ‖iteratedDeriv j g x‖ * |x|^k ≤ C
  even : ∀ x : ℝ, g (-x) = g x
  fourier : 𝓕 g = g

def nome (z : ℂ) := Complex.exp (π * Complex.I * z)
def wall (y : ℝ) : ℂ := 1 + Complex.I*y
def circleCost (m : ℕ) (v : ℝ) := ((m:ℝ)+1)^6 / (v-m)

structure Correctors (b : ℕ → ℝ → ℝ) : Prop where
  good : ∀ m : ℕ, 1 ≤ m → ker (b m)
  hit : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    b m (node n) = Real.exp (node n/2) *
      (if ∃ d : ℕ, 1 ≤ d ∧ d^2*n=m then 1 else 0)
  edge : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, (m:ℝ) < v →
    |b m (Real.log v/2)| ≤ Real.exp ((Real.log v/2)/2) * (C * circleCost m v)
  far : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, 1 ≤ v → (m:ℝ) ≤ ρ*v →
      |b m (Real.log v/2)| ≤ Real.exp ((Real.log v/2)/2) * (C * Real.exp (-c * Real.sqrt v))

end Mesh

end
