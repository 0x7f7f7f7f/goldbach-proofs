import Conjectures.TriangleLogSaving.Ze01.Lap

/- We use allezgavin's ZE01 Laplace conventions. The gamma density and
   rational factors below are adapted to the left half-plane. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal

def posSupp (f : ℝ → ℝ) := ∀ x, x < 0 → f x = 0
def values (T : ℝ) := {v : ℝ | ∃ f, fast 2 f ∧ prob f ∧ posSupp f ∧
    (∀ s, zero s → T < |s.im| → kills f s) ∧
    v = (∫ x : ℝ, Real.exp (x/2) * f x) - 1}
def pulse (T : ℝ) (n : ℕ) (x : ℝ) :=
  if 0 ≤ x then (T^n * x^(n-1) * Real.exp (-(T*x))) / ((n-1).factorial : ℝ) else 0
def gen (T : ℝ) (n : ℕ) (z : ℂ) := ((T:ℂ)/(T-z))^n
def env (T : ℝ) (n : ℕ) (σ : ℝ) := ((T-σ)/T^6)*(T/(T-σ))^n
def analyticLeft (F : ℂ → ℂ) := ∀ z : ℂ, z.re < 4 → AnalyticAt ℂ F z
def realLeft (F : ℂ → ℂ) := ∀ z : ℂ, z.re < 4 → F (star z) = star (F z)
abbrev Root (T : ℝ) := {s : ℂ // zero s ∧ T < |s.im|}
def ord (s : ℂ) := analyticOrderNatAt riemannZeta s
def spike (a z : ℂ) := ((10 : ℂ) / (10 + (a-1/2) - z))^12
def Bound (T : ℝ) (n : ℕ) (F : ℂ → ℂ) :=
  ∀ z : ℂ, z.re ≤ 3 → ‖F z‖ ≤
    (1/T^7)*(T/(T-z.re))^n / (1+(z.im/(T-z.re))^2)

end Causal
