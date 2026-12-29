import Conjectures.TriangleLogSaving.Ze01.Defs

/- Adapted from our ZK01 sharp bound proof by allezgavin. We use the definitions and Laplace machinery of ZE01 (allezgavin).
The sharp test window is the square of the transform of a first Dirichlet mode. -/
noncomputable section
open MeasureTheory ZE
open scoped Real
namespace QuartZ
def wave (x : ℝ) : ℂ := ∫ t in Set.Ioc (-1 : ℝ) 1,
  (Real.cos (π*t/2) : ℂ) * Complex.exp (Complex.I * ↑x * ↑t)
def K (x : ℝ) : ℝ := ‖wave x‖ ^ 2
def raw (a x : ℝ) := Real.exp (-(x^2)) * K (a*x)
def Tail (T : ℝ) (f : ℝ → ℝ) := fast 2 f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kills f s
def Y (T : ℝ) (f : ℝ → ℝ) := T^2*(cost f - 1)
def levels (T : ℝ) := {y : ℝ | ∃ f, Tail T f ∧ Y T f = y}
def smooth (a b x : ℝ) := raw a x * Real.sinc (b*x)^2
def m4 (f : ℝ → ℝ) := ∫ x : ℝ, x^4 * f x
def Q (T b ε : ℝ) := {m : ℝ | ∃ f, Tail T f ∧ Y T f ≤ b + ε ∧ m = T^4 * m4 f}
end QuartZ
