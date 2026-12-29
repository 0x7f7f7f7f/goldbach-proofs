import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.NormalBasis

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

/-- A nonzero integral functional on the root lattice. -/
structure Direction where
  wt : EIC.L →+ ℤ
  i : EIC.I
  ne : wt (EIC.e i) ≠ 0

def tilt (d : Direction) (t : ℝ) (a : EIC.L) : ℝ := Real.exp (t * (d.wt a : ℝ))

def mass (d : Direction) (t : ℝ) (n : ℕ) : ℝ :=
  let _ := normWord_finite n
  let _ := Fintype.ofFinite (NormWord n)
  ∑ w : NormWord n, tilt d t (weight w.val)

end ABEG
