import Conjectures.TriangleLogSaving.Ze01.Defs

/- Adapted from our sharp-tail proof on ZK01 (allezgavin). We use the definitions and Laplace machinery of ZE01 (allezgavin).
The sharp test window is the square of the transform of a first Dirichlet mode. -/
noncomputable section
open MeasureTheory ZE
open scoped Real
namespace StableZ
def wave (x : ℝ) : ℂ := ∫ t in Set.Ioc (-1 : ℝ) 1,
  (Real.cos (π*t/2) : ℂ) * Complex.exp (Complex.I * ↑x * ↑t)
def K (x : ℝ) : ℝ := ‖wave x‖ ^ 2
def raw (a x : ℝ) := Real.exp (-(x^2)) * K (a*x)
def Tail (T : ℝ) (f : ℝ → ℝ) := fast 2 f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kills f s
def Y (T : ℝ) (f : ℝ → ℝ) := T^2*(cost f - 1)
def levels (T : ℝ) := {y : ℝ | ∃ f, Tail T f ∧ Y T f = y}
end StableZ

namespace StableZ
def node (L j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * (π / L)
def avg (L : ℕ) (w : ℕ → ℝ) := (∑ j ∈ Finset.range L, w j) / (L:ℝ)
def poly (L : ℕ) (u : ℕ → ℝ) (x : ℝ) :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 (L-2), u k * Real.cos (k*x)
def G (t : ℝ) := (1-|t|)*Real.cos (π*t)+Real.sin (π*|t|)/π
def rho (T : ℝ) := 1 - 1 / Real.log T
def band (T : ℝ) := (1 - 2 / Real.log T)/2
end StableZ
