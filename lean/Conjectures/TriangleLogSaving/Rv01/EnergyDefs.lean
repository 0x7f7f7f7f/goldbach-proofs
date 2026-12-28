import Conjectures.TriangleLogSaving.Rv01.SieveDefs

noncomputable section
namespace TriangleRv01
open Finset

/-- After factoring out the common carrier, a projection at two points
has at most four complex frequencies. -/
structure Modes (c : Case) where
  s : Finset ℕ
  rates : Fin 4 → ℂ
  coeff : ℕ → Fin 4 → ℂ
  mem : ∀ l ∈ s, l ∈ Finset.Icc 1 c.K
  short : ∀ l ∈ s, Real.log l ≤ c.Z
  size : ∀ l ∈ s, ∀ i, ‖coeff l i‖ ≤ Real.exp (3*c.Z)
  bounded : ∀ i, ‖rates i‖ ≤ 100
  growth : ∀ i, c.H * |(rates i).re| ≤ 5

namespace Modes
variable {c : Case} (m : Modes c)

open scoped Classical in
def value (y : ℝ) : ℂ :=
  ∑ l ∈ m.s, if Real.log l + y ≤ c.H then
    ∑ i : Fin 4, m.coeff l i * Complex.exp (m.rates i * (y:ℂ))
  else 0

def energy (u v : ℝ) : ℝ :=
  ∑ r ∈ c.band u c.H, ‖m.value (Real.log r + v)‖^2 / (r:ℝ)

def Controlled : Prop :=
  ∀ v ∈ Set.Icc (0:ℝ) c.Z,
    m.energy 0 v ≤ c.b.x * (1 + m.energy c.Y 0) ∧
    ∀ y ∈ Set.Icc c.Y c.H, Real.exp (-y/2) * ‖m.value (y+v)‖ ≤ 1/1000

end Modes

def EnergyGoal : Prop := EventuallyFor fun c => ∀ m : Modes c, m.Controlled

end TriangleRv01
