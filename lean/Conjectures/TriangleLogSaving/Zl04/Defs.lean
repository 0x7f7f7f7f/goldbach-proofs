import Conjectures.TriangleLogSaving.Zl04.Weight

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone


def reg (f : ℝ → ℝ) : Prop :=
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
def prob (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1
def full (f : ℝ → ℝ) : Prop := reg f ∧ sym f ∧ prob f ∧ vanish f
def cost (f : ℝ → ℝ) := ∫ x : ℝ, Real.cosh (x/2) * f x
def orb (r : ℝ → ℝ) (x : ℝ) := ∫ y : ℝ, r y * phi (x-y)
def approx (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ → ℝ, Continuous r ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, |r x| ≤ C * Real.exp (-(2/3)*|x|)) ∧
    (∀ x, |orb r x - f x| ≤ ε * Real.exp (-|x|))

end PhiCone
