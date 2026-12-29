import Conjectures.TriangleLogSaving.Zk03.Moment
/- The cosine transform, admissibility and moment terminology are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid
def slack (x : ℝ) := (Real.cosh (x/2)-1) - x^2/8
def A (x : ℝ) := (1 + Real.cos x)/2
def angle (L : ℕ) := π/(L:ℝ)
def U (L : ℕ) (x : ℝ) := Real.cos (angle L)-Real.cos x
def gain (L : ℕ) := (1-A (angle L))/(2*A (angle L)*L)
def V (L : ℕ) (x : ℝ) := gain L*(1+A x)*Real.sin x
def term (L n : ℕ) (x : ℝ) := 2*(-A x)^n *
    (U L x * Real.cos ((n:ℝ)*(L*x)) - V L x * Real.sin ((n:ℝ)*(L*x)))
def polySum (L m : ℕ) (x : ℝ) := U L x + ∑ n ∈ range m, term L (n+1) x
def limitN (L : ℕ) := ⌈512*(L:ℝ)^2*Real.log L⌉₊
end LogGrid
