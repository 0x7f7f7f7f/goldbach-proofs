import Mathlib

/- Analytic conventions adapted from ZE01 by allezgavin. -/
noncomputable section
open MeasureTheory
namespace ZC

def atI (y : ℝ) : ℂ := Complex.I * (y : ℂ)
def rho (y : ℝ) : ℂ := (1/2:ℂ) + atI y
def mu (y : ℝ) := analyticOrderNatAt riemannZeta (rho y)
def hit (y : ℝ) := 0 < y ∧ riemannZeta (rho y) = 0
def J (f : ℝ → ℝ) (y : ℝ) (j : ℕ) :=
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
def kill (f : ℝ → ℝ) (y : ℝ) :=
  0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0
def sym (f : ℝ → ℝ) := ∀ x, f (-x) = f x

abbrev Roots (g : ℝ) := {y : ℝ // hit y ∧ y ≠ g}
def weight (u : ℝ) := Real.exp (-|u|/10)
def pair (b g y : ℝ) := (Real.tanh (Real.pi * |g-y|/(4*b)) *
                 Real.tanh (Real.pi * (g+y)/(4*b)))^(mu y)
def full (b g : ℝ) := ∏' y : Roots g, pair b g y.val
def barrier (g B : ℝ) :=
 IsGLB {v : ℝ | ∃ E : Finset ℝ, (∀ y ∈ E, hit y ∧ y ≠ g) ∧
  v = ∏ y ∈ E, (Real.tanh (Real.pi * |g-y|/4) *
                 Real.tanh (Real.pi * (g+y)/4))^(mu y)} B
def packet (g : ℝ) (z : ℂ) := Complex.exp ((z - atI g)^2) + Complex.exp ((z + atI g)^2)
def fast (a : ℝ) (f : ℝ → ℝ) :=
  Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(a*|x|))
def lap (f : ℝ → ℝ) (z : ℂ) := ∫ x : ℝ, Complex.exp (z*x) * (f x:ℂ)
def Strip (b : ℝ) (F : ℂ → ℂ) := ∀ z : ℂ, |z.re| < b → AnalyticAt ℂ F z
def RealEven (b : ℝ) (F : ℂ → ℂ) :=
  (∀ z : ℂ, |z.re| < b → F (-z) = F z) ∧
  (∀ z : ℂ, |z.re| < b → F (star z) = star (F z))
def divAt (F : ℂ → ℂ) (w : ℂ) (n : ℕ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ ∀ᶠ z in nhds w, F z = (z-w)^n * g z
end ZC
