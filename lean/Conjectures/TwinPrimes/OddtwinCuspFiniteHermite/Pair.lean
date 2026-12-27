import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Kernel

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]

def cross (π : K[X] →+* R) (H : K[X]) (n : ℕ) (F G : Key K → Vec R) : ℂ :=
  ∑ p ∈ cells K n, ∑ q ∈ cells K n, (siteWeight p : ℂ) * (siteWeight q : ℂ) *
    kernel π H p q (F p) (G q)

def sq (n : ℕ) (F : Key K → Vec R) : ℝ :=
  ∑ p ∈ cells K n, siteWeight p * ‖F p‖ ^ 2

def Nice (b : K[X]) (n : ℕ) (F : Key K → Vec R) : Prop :=
  (∀ p, Regular (F p)) ∧ (∀ p, ¬ FitsAt b p → F p = 0) ∧
  ∑ p ∈ cells K n, (siteWeight p : ℂ) * total (F p) = 0

end Herm
end
