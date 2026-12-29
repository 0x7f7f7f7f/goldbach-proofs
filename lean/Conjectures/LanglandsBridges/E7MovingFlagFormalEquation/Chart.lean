import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common

noncomputable section
open scoped Classical
namespace EMF

abbrev H := Fin 10
def tangent : Fin 16 → L :=
  ![![0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1],
    ![1, 0, 0, 0, 1, 1, 1],
    ![1, 0, 1, 0, 1, 1, 1],
    ![1, 1, 0, 0, 1, 1, 1],
    ![1, 0, 1, 1, 1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1],
    ![2, 1, 1, 0, 1, 1, 1],
    ![2, 1, 1, 0, 2, 1, 1],
    ![2, 1, 1, 1, 1, 1, 1],
    ![2, 1, 1, 1, 2, 1, 1],
    ![2, 1, 2, 1, 1, 1, 1],
    ![2, 1, 2, 1, 2, 1, 1],
    ![3, 1, 2, 1, 2, 1, 1],
    ![3, 2, 2, 1, 2, 1, 1]]

def deep : Fin 10 → L :=
  ![![2, 1, 1, 0, 2, 2, 1],
    ![2, 1, 1, 1, 2, 2, 1],
    ![2, 1, 2, 1, 2, 2, 1],
    ![3, 1, 2, 1, 2, 2, 1],
    ![3, 1, 2, 1, 3, 2, 1],
    ![3, 2, 2, 1, 2, 2, 1],
    ![3, 2, 2, 1, 3, 2, 1],
    ![4, 2, 2, 1, 3, 2, 1],
    ![4, 2, 3, 1, 3, 2, 1],
    ![4, 2, 3, 2, 3, 2, 1]]

def rootY (i : T) : L := Fin.lastCases (e 6) tangent i

def chartWord {A : Type} (x y : T → A) : List (L × A) :=
  (List.finRange 16).map (fun i => (tangent i - e 6, x i.castSucc)) ++
  (List.finRange 16).map (fun i => (-tangent i, y i.castSucc)) ++ [(-(e 6), y 16)]

variable {A : Type} [CommRing A]

def qf (x : T → A) : Fin 10 → A :=
  ![-x 0 * x 9 - x 1 * x 8 - x 2 * x 6 + x 3 * x 4,
    -x 0 * x 11 - x 1 * x 10 - x 2 * x 7 + x 4 * x 5,
    -x 0 * x 13 - x 1 * x 12 - x 3 * x 7 + x 5 * x 6,
    -x 0 * x 14 + x 10 * x 3 - x 12 * x 2 - x 5 * x 8,
    x 1 * x 14 + x 11 * x 3 - x 13 * x 2 - x 5 * x 9,
    -x 0 * x 15 - x 10 * x 6 + x 12 * x 4 + x 7 * x 8,
    x 1 * x 15 - x 11 * x 6 + x 13 * x 4 + x 7 * x 9,
    x 10 * x 9 - x 11 * x 8 - x 14 * x 4 - x 15 * x 2,
    -x 12 * x 9 + x 13 * x 8 + x 14 * x 6 + x 15 * x 3,
    -x 10 * x 13 + x 11 * x 12 - x 14 * x 7 - x 15 * x 5]

def qpol (x b : T → A) : Fin 10 → A :=
  ![-b 0 * x 9 - b 1 * x 8 - b 2 * x 6 + b 3 * x 4 + b 4 * x 3 - b 6 * x 2 - b 8 * x 1 - b 9 * x 0,
    -b 0 * x 11 - b 1 * x 10 - b 10 * x 1 - b 11 * x 0 - b 2 * x 7 + b 4 * x 5 + b 5 * x 4 - b 7 * x 2,
    -b 0 * x 13 - b 1 * x 12 - b 12 * x 1 - b 13 * x 0 - b 3 * x 7 + b 5 * x 6 + b 6 * x 5 - b 7 * x 3,
    -b 0 * x 14 + b 10 * x 3 - b 12 * x 2 - b 14 * x 0 - b 2 * x 12 + b 3 * x 10 - b 5 * x 8 - b 8 * x 5,
    b 1 * x 14 + b 11 * x 3 - b 13 * x 2 + b 14 * x 1 - b 2 * x 13 + b 3 * x 11 - b 5 * x 9 - b 9 * x 5,
    -b 0 * x 15 - b 10 * x 6 + b 12 * x 4 - b 15 * x 0 + b 4 * x 12 - b 6 * x 10 + b 7 * x 8 + b 8 * x 7,
    b 1 * x 15 - b 11 * x 6 + b 13 * x 4 + b 15 * x 1 + b 4 * x 13 - b 6 * x 11 + b 7 * x 9 + b 9 * x 7,
    b 10 * x 9 - b 11 * x 8 - b 14 * x 4 - b 15 * x 2 - b 2 * x 15 - b 4 * x 14 - b 8 * x 11 + b 9 * x 10,
    -b 12 * x 9 + b 13 * x 8 + b 14 * x 6 + b 15 * x 3 + b 3 * x 15 + b 6 * x 14 + b 8 * x 13 - b 9 * x 12,
    -b 10 * x 13 + b 11 * x 12 + b 12 * x 11 - b 13 * x 10 - b 14 * x 7 - b 15 * x 5 - b 5 * x 15 - b 7 * x 14]

def gl (x : T → A) : Fin 17 → A :=
  ![x 1,
    x 2,
    -x 3 - x 4,
    -x 5 - x 6,
    -x 6,
    -x 7,
    -x 7 - x 8,
    -x 10,
    -x 10 - x 9,
    -x 0 * x 9 - x 1 * x 8 - x 11 - x 2 * x 6 + x 3 * x 4,
    -x 11 - x 12,
    -x 0 * x 11 - x 1 * x 10 - x 13 - x 2 * x 7 + x 4 * x 5,
    -x 13,
    -x 0 * x 13 - x 1 * x 12 + x 14 - x 3 * x 7 + x 5 * x 6,
    -x 0 * x 14 + x 10 * x 3 - x 12 * x 2 + x 15 - x 5 * x 8,
    x 16 - x 0 * x 15 - x 10 * x 6 + x 12 * x 4 + x 7 * x 8,
    x 0]


def pair (x y : T → A) : A := ∑ i : J, x i.castSucc * y i.castSucc

def lb (l : L → A) (i : T) : A := l (rootY i)

def chartL (x y : T → A) : A := ∑ i, gl x i * y i

def chartQ (l : L → A) (x y : T → A) : A :=
  (y 16 - pair x y) * (pair (lb l) y + l (e 6) * y 16) +
  ∑ i : H, (l (deep i) + qpol x (lb l) i + l (e 6) * qf x i) * qf y i

def chart (l : L → A) (x y : T → A) : A := chartL x y + chartQ l x y

def lineX (s : A) : T → A := ![0,0,0,s,-s,0,0,0,0,0,0,-s^2,s^2,0,0,0,s^3]

def lineN (s : A) : T → A := ![0,0,0,-s,s,0,0,0,0,0,0,1,-1,0,0,0,-s^2]

def via {K : Type} [Field K] (l : L → PowerSeries K) (t : O K) (b : L) : O K :=
  PowerSeries.subst t (l b)

def fibre {K : Type} [Field K] (l : L → PowerSeries K) (x y : T → O K) : O K :=
  chart (via l (x 16)) x y

end EMF
