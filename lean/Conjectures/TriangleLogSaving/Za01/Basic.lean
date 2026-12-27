import Mathlib

/- Bilateral Laplace coordinates centered on the critical line. -/
noncomputable section
open MeasureTheory
namespace ZetaWindow

def zero (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0

def J (f : ℝ → ℝ) (s : ℂ) (j : ℕ) : ℂ :=
  ∫ x : ℝ, (x : ℂ)^j * Complex.exp ((s-1/2)*x) * f x

def vanish (f : ℝ → ℝ) : Prop := ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0

def sym (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

def phi (x : ℝ) : ℝ := ∑' n : ℕ,
  let u := Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x)
  (4*u^2-6*u) * Real.exp (x/2-u)

def basis (m : ℕ) (j : Fin (m+1)) : ℝ → ℝ := iteratedDeriv (2*j.val) phi

def theta (x : ℝ) : ℝ := ∑' n : ℕ,
  Real.exp (x/2 - Real.pi * ((n:ℝ)+1)^2 * Real.exp (2*x))

def decay (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
    |f x| ≤ C * Real.exp (a*|x|-Real.pi*Real.exp (2*|x|))

def env (m : ℕ) (f : ℝ → ℝ) : Prop := decay (9/2+4*(m:ℝ)) f

def trans (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp ((s-1/2)*x) * f x

def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

def growth (F : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ,
    ‖F z‖ ≤ Real.exp (A * ((1 + ‖z‖) * Real.log (2 + ‖z‖)))

end ZetaWindow
