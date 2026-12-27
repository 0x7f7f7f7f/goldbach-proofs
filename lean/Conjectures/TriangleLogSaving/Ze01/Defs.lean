import Mathlib

noncomputable section
open MeasureTheory
namespace ZE

def zero (s : ℂ) := 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
def J (f : ℝ → ℝ) (s : ℂ) (j : ℕ) :=
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
def sym (f : ℝ → ℝ) := ∀ x, f (-x) = f x
def prob (f : ℝ → ℝ) :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
def reg (f : ℝ → ℝ) :=
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
def kills (f : ℝ → ℝ) (s : ℂ) :=
   0 < analyticOrderNatAt riemannZeta s ∧
   ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
def cost (f : ℝ → ℝ) := ∫ x : ℝ, Real.cosh (x/2) * f x
def costs (I : Set ℝ) := {c : ℝ | ∃ f : ℝ → ℝ,
  reg f ∧ prob f ∧ sym f ∧
  (∀ s, zero s → |s.im| ∈ I → kills f s) ∧ c = cost f}

def fast (a : ℝ) (f : ℝ → ℝ) :=
  Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(a*|x|))
def lap (f : ℝ → ℝ) (z : ℂ) := ∫ x : ℝ, Complex.exp (z*x) * (f x:ℂ)
def Strip (F : ℂ → ℂ) := ∀ z : ℂ, |z.re| < 3 → AnalyticAt ℂ F z
def RealEven (F : ℂ → ℂ) :=
  (∀ z : ℂ, |z.re| < 3 → F (-z) = F z) ∧
  (∀ z : ℂ, |z.re| < 3 → F (star z) = star (F z))
def divAt (F : ℂ → ℂ) (w : ℂ) (n : ℕ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ ∀ᶠ z in nhds w, F z = (z-w)^n * g z

end ZE
