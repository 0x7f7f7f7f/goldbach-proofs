import Mathlib

noncomputable section
open scoped Classical
namespace EMF

abbrev I := Fin 7
abbrev L := I → ℤ
abbrev J := Fin 16
abbrev T := Fin 17
abbrev P := Fin 34
abbrev O (K : Type) := MvPowerSeries P K

def D (a b : L) : ℤ :=
  (∑ i : Fin 7, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6

def e (i : I) : L := fun j => if i = j then 1 else 0
def theta : L := ![4,2,3,2,3,2,1]
def beta : L := ![3,2,2,1,2,1,0]
def ip (a b : L) := D a b + D b a
def sign (A : Type) [CommRing A] (a b : L) : A := if D a b % 2 = 0 then 1 else -1
def out (a : L) := D a a = 1 ∧ a 6 = 1
def lin (a : L) := out a ∧ a 5 = 1
def j (i : J) : P := ⟨i.val, Nat.lt_trans i.isLt (by decide : 16 < 34)⟩
abbrev V (A : Type) := (I → A) × (L → A)

variable {A : Type} [CommRing A]

def E (A : Type) [CommRing A] (a : L) : V A :=
  (0, fun b => if b = a then 1 else 0)

def ad (a : L) (v : V A) : V A :=
  let m := ∑ i : Fin 7, ((D a (e i) + D (e i) a : ℤ) : A) * v.1 i
  ((fun i : Fin 7 => -(a i : A) * v.2 (-a)),
    (fun b : L =>
      (if b = a then -m else 0) +
      (if D b b = 1 ∧ D (b - a) (b - a) = 1 then
        (if D a (b - a) % 2 = 0 then (1 : A) else -1) * v.2 (b - a)
      else 0)))

def step (v : V A) (p : L × A) : V A :=
  v + p.2 • ad p.1 v + (p.2 ^ 2 * v.2 (-p.1)) • E A p.1

def evalH (S : Finset L) (l : L → A) (t : A) (v : V A) : A :=
  (∑ i : Fin 6, v.2 (e i.castSucc)) + t * v.2 (-beta) + ∑ b ∈ S, l b * v.2 (-b)

def c₁ (l : L → A) := l ![3,1,2,1,3,2,1] + l ![3,2,2,1,2,2,1]
def c₂ (l : L → A) :=
  l ![2,1,1,0,2,2,1] - l ![2,1,1,1,2,1,1] + l ![2,1,2,1,1,1,1]

end EMF
