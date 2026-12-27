import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Pair
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Line
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Spin

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K R I : Type} [Field K] [Fintype K] [CommRing R] [Fintype R] [Fintype I]
def atom (π : K[X] →+* R) (x : Site K) (p : Key K) : Vec R :=
  if x.key = p then line π x.U else 0

def spray (π : K[X] →+* R) (x : Site K) (p : Key K) : Vec R :=
  ∑ r : GroupAt x, atom π (spin x r) p

def cloud (π : K[X] →+* R) (X : I → Site K) (z : I → ℂ) (p : Key K) : Vec R :=
  ∑ i, z i • spray π (X i) p

def coeff (Q H : K[X]) {J : Type} [Fintype J]
    (X : I → Site K) (Y : J → Site K) (z : I → ℂ) (w : J → ℂ) : ℂ :=
  ∑ i, ∑ j, ((hits Q H (X i) (Y j)).card : ℂ) * starRingEnd ℂ (z i) * w j

end Herm
end
