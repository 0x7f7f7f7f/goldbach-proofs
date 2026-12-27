import Conjectures.TriangleLogSaving.Ig04.Z03Zone
import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt

noncomputable section
namespace Ig04Core
open Shape Weave Finset MeasureTheory

/-- The continuous approximation with sign chosen after each convolution. -/
def rowTerm (K j N : ℕ) : ℝ :=
  ∫ y in Set.Iic (Real.log N), y * Shape.density (Weave.layer K j) y

def model (K N : ℕ) (alternating : Bool) : ℝ :=
  ∑ j ∈ Icc 1 N, (if alternating then (-1 : ℝ)^(j+1) else 1) * rowTerm K j N

def multiplicity (E : ℕ → Finset ℕ) (N n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, if n ∈ E j then (1:ℝ) else 0

def History (K : ℕ) (R : ℕ → Bool) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∃ E : ℕ → Finset ℕ,
    (∀ j ∈ Icc 1 N, E j ⊆ Weave.yard K j) ∧
    (∀ j ∈ Icc 1 N, ∀ t : ℝ,
      ‖(∑ n ∈ E j, Shape.atom (Real.log n) t) - Weave.layer K j t‖ ≤
        Real.exp (0.26 * Shape.ledge K j) * Shape.growth t) ∧
    ∑ n ∈ Icc 2 N, Shape.light n * |(if R n then (1:ℝ) else 0) - multiplicity E N n| ≤ B

def Approximate (K : ℕ) (R : ℕ → Bool) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
    |(∑ n ∈ Icc 1 N, Swing.move R n) - model K N true| ≤ B * (N : ℝ) ^ (0.45 : ℝ) ∧
    Swing.mass R N ≤ model K N false + B * (N : ℝ) ^ (0.45 : ℝ)

def ContinuousBound (K : ℕ) (a c : ℝ) (z : ℂ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
    |model K N true + 2 * (((N : ℂ) ^ z / z).re)| ≤ B * (N : ℝ) ^ c ∧
    model K N false ≤ B * (N : ℝ) ^ a

end Ig04Core
