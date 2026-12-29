import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords

noncomputable section
open scoped Classical
namespace EMF
namespace Conic

variable {A : Type} [CommRing A]

def reg : T → L :=
  ![tangent 5, tangent 7, tangent 10, tangent 11, tangent 12, tangent 13, deep 1,
    tangent 14, deep 2, tangent 15, deep 3, deep 5, deep 4, deep 6, deep 7, deep 8, deep 9]

def n (m : L → A) (u : A) : T → A :=
  let l := m ∘ reg
  ![-u, l 0, l 1, 0, l 2, l 4, l 3 - l 4, l 6 - l 5, l 6,
    -l 8 - l 7, -l 8, l 9, l 10 + l 9, l 11, l 13, -l 14, -l 15]

def d (m : L → A) (u z : A) (i : T) : A :=
  z * n m u i + (if i = 3 then -1 else if i = 4 then 1 else 0)

def F (d : T → A) : A := d 0 * d 9 + d 1 * d 7 + d 2 * d 5 - d 3 * d 4

def X (d : T → A) : T → A :=
  ![d 0 * d 11 + d 1 * d 10 + d 2 * d 8 - d 4 * d 6,
    -d 0 * d 13 - d 1 * d 12 - d 3 * d 8 + d 5 * d 6,
    d 0 * d 14 - d 10 * d 3 + d 12 * d 2 + d 6 * d 7,
    -d 0 * d 15 - d 10 * d 5 + d 12 * d 4 + d 7 * d 8,
    d 1 * d 14 + d 11 * d 3 - d 13 * d 2 - d 6 * d 9,
    d 0 * d 16,
    -d 1 * d 15 + d 11 * d 5 - d 13 * d 4 - d 8 * d 9,
    d 1 * d 16,
    d 10 * d 9 - d 11 * d 7 - d 14 * d 4 - d 15 * d 2,
    d 12 * d 9 - d 13 * d 7 - d 14 * d 5 - d 15 * d 3,
    d 2 * d 16, d 3 * d 16, d 4 * d 16, d 5 * d 16, d 7 * d 16, d 9 * d 16, 0]

def R (d : T → A) : T → A :=
  ![0, 0, 0, 0, 0, -d 9, 0, -d 7, 0, 0, -d 5, d 4, d 3, -d 2, -d 1, -d 0, -d 16]

def U (d : T → A) : H → A :=
  ![d 6 * d 15 + d 8 * d 14 + d 10 * d 13 - d 11 * d 12,
    -d 6 * d 16, -d 8 * d 16, -d 10 * d 16, -d 12 * d 16, -d 11 * d 16,
    -d 13 * d 16, -d 14 * d 16, -d 15 * d 16, -(d 16 ^ 2)]

def xx (d : T → A) (c : A) (i : T) := c * X d i
def rr (d : T → A) (c : A) (i : T) := c * R d i

def LS (d : T → A) : T → A :=
  ![d 1, d 2, d 3 + d 4, d 5 + d 6, d 5, d 8 - d 7, d 8, d 10 - d 9,
    -d 10, d 11, d 12 - d 11, d 13, -d 13, d 14, -d 15, -d 16, 0]

def LT (d : T → A) (m : L → A) : T → A :=
  ![m (tangent 0), m (tangent 1), m (tangent 2), m (tangent 3), m (tangent 4),
    d 1, m (tangent 6), d 2, m (tangent 8), m (tangent 9),
    d 3 + d 4, d 5 + d 6, d 5, d 8 - d 7, d 10 - d 9, d 11, m (e 6)]

def LD (d : T → A) (m : L → A) : H → A :=
  ![m (deep 0), d 8, -d 10, d 12 - d 11, -d 13, d 13, d 14, -d 15, -d 16, 0]

def Fits (d : T → A) (m : L → A) : Prop :=
  lb m = LT d m ∧ (fun i => m (deep i)) = LD d m

def G (x : T → A) (v : H → A) : T → A :=
  ![x 1, x 2, -x 3 - x 4, -x 5 - x 6, -x 6, -x 7, -x 7 - x 8, -x 10,
    -x 10 - x 9, v 0 - x 11, -x 11 - x 12, v 1 - x 13, -x 13, v 2 + x 14,
    v 3 + x 15, x 16 + v 5, x 0]

def dx (m : L → A) (x y a : T → A) : A :=
  (∑ i, G a (qpol x a) i * y i) -
    pair a y * (pair (lb m) y + m (e 6) * y 16) +
    ∑ i : H, (qpol a (lb m) i + m (e 6) * qpol x a i) * qf y i

def dy (m : L → A) (x y b : T → A) : A :=
  chartL x b + (b 16 - pair x b) * (pair (lb m) y + m (e 6) * y 16) +
    (y 16 - pair x y) * (pair (lb m) b + m (e 6) * b 16) +
    ∑ i : H, (m (deep i) + qpol x (lb m) i + m (e 6) * qf x i) * qpol y b i

def dxH (d : T → A) (m : L → A) (a : T → A) : A :=
  (∑ i, G (fun j => F d * a j) (qpol (X d) a) i * R d i) -
    pair a (R d) * (pair (lb m) (R d) + m (e 6) * R d 16) -
    F d * qpol a (lb m) 9 - m (e 6) * qpol (X d) a 9

def dyH (d : T → A) (m : L → A) (b : T → A) : A :=
  F d * (∑ i, G (X d) (U d) i * b i) +
    (F d * b 16 - pair (X d) b) * (pair (lb m) (R d) + m (e 6) * R d 16) +
    (F d * R d 16 - pair (X d) (R d)) * (pair (lb m) b + m (e 6) * b 16) +
    ∑ i : H, (F d * m (deep i) + qpol (X d) (lb m) i + m (e 6) * U d i) * qpol (R d) b i

end Conic
end EMF
