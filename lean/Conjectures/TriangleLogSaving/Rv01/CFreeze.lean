import Conjectures.TriangleLogSaving.Rv01.CLowFactors

noncomputable section
namespace TriangleRv01.Low.Setup
open PrimeRows Finset Osc
open scoped Classical
variable {c : Case} (e : Setup c)

/-- Replace only the coordinates of the primes at or below q. -/
def freeze (x : Point c) (y : X c.K) : X c.K :=
  fun i => if i.val ∈ P e.q then value x i.val else y i

end TriangleRv01.Low.Setup
