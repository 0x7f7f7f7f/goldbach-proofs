import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Site
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup033DoubleMove

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
def kernel (π : K[X] →+* R) (H : K[X]) (p q : Key K) (F G : Vec R) : ℂ :=
  ∑ M ∈ blockSet H p q, ⟪op π M F,G⟫_ℂ

def rate (H : K[X]) : ℝ :=
  (1+2*(Fintype.card K : ℝ)^3) * ((OddEulerRemoval.divs H).card : ℝ) * rootSize H

def decay (K : Type) [Field K] [Fintype K] (d : ℕ) (p q : Key K) :=
  (Real.sqrt (Fintype.card K : ℝ))⁻¹ ^ (q.1-(p.1+d) + (p.1-(q.1+d)))

end Herm
end
