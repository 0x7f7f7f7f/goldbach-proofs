import Conjectures.TriangleLogSaving.Zd04.Basic

/- Stability on the half-log grid. The subtracted Gaussian has a
   convergent dilation integral even at the small end of the scale. -/
noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped Real
namespace GridStability

def bounded (f : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j f x| ≤ Real.exp (-|x|)

def samples (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |f (node n)| ≤ δ

def envelope (W : ℝ → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ 2 W ∧ ∀ j : ℕ, j ≤ 2 → ∀ r : ℝ,
    |iteratedDeriv j W r| ≤ C * Real.exp (-r)

def line (s : ℂ) : Prop := s.re = 5/4

def weight (W : ℝ → ℝ) (s : ℂ) (r : ℝ) : ℂ :=
  Complex.exp ((s-1/2)*r) * W r

def pulse (W : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ, (Real.exp (r/2) : ℂ) * W r *
    (Complex.exp (π*Complex.I*z*Real.exp (2*r)) - 1)

def profile (W : ℝ → ℝ) (x : ℝ) : ℂ := pulse W x

def axis (W : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.exp (x/2) : ℂ) * pulse W (Complex.I * Real.exp (2*x))

def lap (L : ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(s-1/2)*x) * L x

def band : Set ℂ := {s | |s.re - 1/2| < 1}

def spectrum (D : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(π:ℂ)*Complex.I*u*x) * D x

def phase : ℂ := Complex.sqrt (-Complex.I)

structure Arch (H : ℝ → ℂ) (C : ℝ) : Prop where
  cont : Continuous H
  zero : H 0 = 0
  refl : ∀ x : ℝ, H (-x) = star (H x)
  smooth : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ H x
  twice : ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ (deriv H) x
  first : ∀ x : ℝ, x ≠ 0 → ‖deriv H x‖ ≤ C * |x| ^ (-(3:ℝ)/4)
  second : ∀ x : ℝ, x ≠ 0 → ‖deriv (deriv H) x‖ ≤ C * |x| ^ (-(7:ℝ)/4)
  small : ∀ x : ℝ, x ≠ 0 → ‖H x‖ ≤ C * |x| ^ ((1:ℝ)/4)

def dual (H : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → H (-1/x) = phase * (Real.sqrt x : ℂ) * H x

def wrap (D : ℝ → ℂ) (x : ℝ) : ℂ := ∑' k : ℤ, D (x + 2*k)

end GridStability
