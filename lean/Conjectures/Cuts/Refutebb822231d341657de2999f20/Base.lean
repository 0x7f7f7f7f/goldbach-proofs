import Mathlib

noncomputable section
open MeasureTheory Set
open scoped Real
namespace OneSide

def z (u : ℝ) : ℝ := Real.exp (-Real.pi * u^2)
def G (g : ℝ → ℝ) (s : ℝ) :=
  ∫ r : ℝ, g r * (Real.exp (-Real.pi * s * (Real.exp r)^2) - 1)
def C (g : ℝ → ℝ) (u : ℝ) :=
  ∫ r : ℝ, g r * (Real.cos (2 * Real.pi * u * Real.exp r) - 1)

def Good (g : ℝ → ℝ) : Prop := Continuous g ∧
  ∃ a : ℝ, 0 < a ∧ Integrable (fun r => g r * Real.exp r * Real.exp (a * Real.exp r))

def Thin (g : ℝ → ℝ) : Prop := Continuous g ∧
  (∀ r : ℝ, 0 < r → g r = 0) ∧ Integrable (fun r => g r * Real.exp r)

def RealAnalytic (D : ℝ → ℝ) : Prop := ∀ u, AnalyticAt ℝ D u

def Phi (D : ℝ → ℝ) (s : ℝ) :=
  ∫ u : ℝ, D u * Real.exp (-Real.pi * s * u^2)

end OneSide
