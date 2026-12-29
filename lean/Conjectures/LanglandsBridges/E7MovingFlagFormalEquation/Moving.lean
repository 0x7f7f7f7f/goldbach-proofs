import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {A K : Type} [CommRing A] [Field K]

def sliceX (w : J → A) : T → A :=
  ![w 15,w 0,w 1,0,-w 2,-w 3 + w 4,-w 4,-w 5,w 5 - w 6,w 7 - w 8,
    -w 7,-w 9,w 9 - w 10,-w 11,w 12,w 13,w 14]
def sliceY (w : J → A) : T → A :=
  ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10,0,w 11,w 12,w 13,w 14,w 15]
def left (w : U → A) (i : J) := w (.inl i)
def right (w : U → A) (i : J) := w (.inr i)
def xpart (a : T → O K) (i : T) : O K :=
  lineX leg i + sliceX (left uvar) i + chi * a i
def ypart (b : T → O K) (i : T) : O K :=
  chi * lineN leg i + sliceY (right uvar) i + chi ^ 2 * b i
def moved (l : L → PowerSeries K) (a b : T → O K) : O K :=
  fibre l (xpart a) (ypart b)
def lzero (l : L → PowerSeries K) (r : L) := PowerSeries.constantCoeff (l r)
def residue (l : L → PowerSeries K) : O K :=
  chartQ (via l (leg ^ 3)) (lineX leg) (lineN leg)
def headQ (l : L → PowerSeries K) (w : J → K) : K :=
  chartQ (lzero l) 0 (sliceY w)
def eval0 (a : T → O K) (i : T) := constantCoeff (a i)
def extendsY (w : J → K) (c : K) : T → K := fun i => sliceY w i + c * lineN 0 i

def good (f g : O K) (v : U → K) (c : K) : Prop :=
  ∃ h : O K, probe v c f = chi ^ 2 * h ∧ onLine h = g

def first (f d : O K) : Prop :=
  (∀ (x : J → K) (c : K), good f (d * C c ^ 2) (Sum.elim x 0) c) ∧
  ∃ q : (J → K) → K, ∀ v : U → K, ∃ h : O K,
    probe v 0 f = chi ^ 2 * h ∧ constantCoeff h = mixed v + q (right v)

end EMF
