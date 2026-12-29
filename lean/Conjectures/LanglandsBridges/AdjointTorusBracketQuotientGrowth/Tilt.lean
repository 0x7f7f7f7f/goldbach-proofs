import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.NormalBasis

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

def tilt (t : ℝ) (a : EIC.L) : ℝ := Real.exp (t * (a 0 : ℝ))

def mass (t : ℝ) (n : ℕ) : ℝ :=
  let _ := normWord_finite n
  let _ := Fintype.ofFinite (NormWord n)
  ∑ w : NormWord n, tilt t (weight w.val)

end ATQ
