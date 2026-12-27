import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Core
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction

/- Reduced bases use the framed links of quietsmile's DSWBlock. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

structure Site (K : Type) [Field K] where
  ht : ℕ
  D : Arr K
  U : Arr K[X]
  one : U.det = 1
  inv : D.det ≠ 0

variable {K : Type} [Field K]
abbrev Key (K : Type) := ℕ × Arr K

def Site.key (x : Site K) : Key K := (x.ht,x.D)
def FitsAt (h : K[X]) (p : Key K) : Prop :=
  p.1 % 2 = h.natDegree % 2 ∧ p.2.det = h.leadingCoeff

variable [Fintype K]
def blockSet (H : K[X]) (p q : Key K) : Finset (Arr K[X]) :=
  (links q.1 p.1 H).filter fun M => face q.1 p.1 H M * q.2 = p.2

def hits (Q H : K[X]) (x y : Site K) : Finset (Arr K[X]) :=
  (blockSet H x.key y.key).filter fun M => Q ∣ (x.U*M*y.U.adj).c

def At (A : Arr K[X]) (x : Site K) : Prop :=
  ∃ v : ℕ, ∃ B : Arr K[X], Tight (x.ht+v) v 0 0 B ∧
    edge (x.ht+v) v 0 0 B = x.D ∧ x.U*B=A

def siteWeight (p : Key K) := volume K p.1
def cells (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset (Key K) :=
  range n ×ˢ univ

end Herm
end
