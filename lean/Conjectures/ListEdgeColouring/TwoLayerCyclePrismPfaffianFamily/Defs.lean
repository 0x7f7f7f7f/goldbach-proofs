import Mathlib
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEBurnside
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterFixedCrossSign

/- Sebastian Sonntag, sebthedoc/list-edge-coloring-gp at fa3a785e5478,
   PROOF_REDUCTION. Two-layer language of dts0 and crossing bridge of chan1h. -/
noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

abbrev en (p : ℕ) := (Subtype.val : Edge p → Sym2 (Vert p))
abbrev ord (p : ℕ) [NeZero p] := (finToLayers p).toEmbedding

def rim (b : Bool) (x : ZMod p) : Edge p :=
  ⟨s((b,x),(b,x+1)), by simp⟩

def graph (p : ℕ) [Fact p.Prime] : Finset (Edge p) :=
  univ.filter (fun e => (∃ b x, e = rim b x) ∨ ∃ x d, d ≠ 0 ∧ e = crossEdge x d)

def fac (p : ℕ) [Fact p.Prime] := LecCross.Facts (en p) (graph p) (p+1)
def stationary (p : ℕ) [Fact p.Prime] :=
  (fac p).filter (fun F => ∀ a, familyImage (diagonal a) F = F)

abbrev Index (p : ℕ) := Fin (p-2)
abbrev Perm (p : ℕ) := Equiv.Perm (Index p)
def z (i : Index p) : ZMod p := ↑(i.val+2 : ℕ)
def diff (σ : Perm p) (i : Index p) := z (σ i) - z i
def Fit (σ : Perm p) (t d : ZMod p) : Prop :=
  d ≠ 0 ∧ Function.Injective (diff σ) ∧
  ∀ i, diff σ i + t ≠ 0 ∧ diff σ i + t ≠ d

def fan (σ : Perm p) (t : ZMod p) : Finset (Edge p) :=
  insert (rim false 0) (insert (rim true t) (univ.image fun i => crossEdge (z i) (diff σ i+t)))

def orbit (M : Finset (Edge p)) := univ.image (fun a => matchImage (diagonal a) M)
def train (σ : Perm p) (t d : ZMod p) := insert (diagonalMatching d) (orbit (fan σ t))
