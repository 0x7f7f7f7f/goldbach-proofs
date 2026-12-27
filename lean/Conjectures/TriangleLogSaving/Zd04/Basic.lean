import Conjectures.TriangleLogSaving.Za01.Basic

/- Half-logarithm sampling. The contour construction uses the positive Fourier
   eigenspace of Radchenko and Viazovska, Fourier interpolation on the real line,
   Proposition 1. We only need a triangular family, so monomials suffice. -/
noncomputable section
open Set MeasureTheory ZetaWindow
namespace HalfLog

def reg (f : ℝ → ℝ) : Prop :=
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)

def ker (f : ℝ → ℝ) : Prop := sym f ∧ reg f ∧ vanish f

def prob (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1

def node (n : ℕ) : ℝ := Real.log (n:ℝ) / 2

def rapid (f : ℝ → ℝ) : Prop := ∀ a : ℝ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |f x| ≤ C * Real.exp (-a*|x|)

def arc (t : ℝ) : ℂ := (t + Complex.I) / (1 + Complex.I*t)

def speed (t : ℝ) : ℂ := 2 / (1 + Complex.I*t)^2

def weight (g : ℂ → ℂ) (t : ℝ) : ℂ := speed t * g (arc t)

def arcInt (g : ℂ → ℂ) : ℂ := ∫ t : ℝ in Ioo (-1) 1, weight g t

def flat (g : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z) ∧
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (-1:ℝ) 1, ‖g (arc t)‖ ≤ C * (arc t).im ^ m

def cusp (g : ℂ → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → z.im ≤ 1 →
    (|z.re-1| ≤ z.im ∨ |z.re+1| ≤ z.im) → ‖g z‖ ≤ C * z.im ^ m

def form (k : ℕ) (z : ℂ) : ℂ :=
  jacobiTheta z ^ 3 * ((jacobiTheta z / ModularForm.eta z)^12)^k

def centered (k : ℕ) (z : ℂ) : ℂ :=
  form k z - (arcInt (form k) / 2) * form 0 z

def wave (z : ℂ) (x : ℝ) : ℂ := jacobiTheta (z * Real.exp (2*x)) - 1

def packet (g : ℂ → ℂ) (x : ℝ) : ℝ :=
  Real.exp (x/2) * (∫ t : ℝ in Ioo (-1) 1, weight g t * wave (arc t) x).re

def twisted (n : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z * (jacobiTheta (z*n) - 1)

end HalfLog
