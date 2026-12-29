import Mathlib

noncomputable section
open scoped Classical
namespace ERL

abbrev I := Fin 7
abbrev L := I → ℤ

def D (a b : L) : ℤ :=
  (∑ i : Fin 7, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6

def e (i : I) : L := fun j => if i = j then 1 else 0
abbrev Rt (a : L) : Prop := D a a = 1
abbrev Root := {a : L // Rt a}

def ip (a b : L) := D a b + D b a
def refl (a b : L) := b - ip a b • a
def ht (a : L) := ∑ i, a i
def wt (κ : I → ℕ) (a : L) := ∑ i, a i * (κ i : ℤ)
def beta : L := ![3,2,2,1,2,1,0]
def sign (K : Type) [CommRing K] (a b : L) : K := if D a b % 2 = 0 then 1 else -1

abbrev Space (K : Type) := (I → K) × (Root → K)
abbrev Op (K : Type) [CommRing K] := Module.End K (Space K)

def coord {K : Type} [CommRing K] (v : Space K) (a : L) : K :=
  if h : Rt a then v.2 ⟨a,h⟩ else 0

def cart {K : Type} [CommRing K] (h : I → K) : Space K := (h, 0)

def cor (K : Type) [CommRing K] (a : L) : Space K := cart (fun i => (a i : K))

def rv (K : Type) [CommRing K] (a : L) : Space K :=
  (0, fun b => if b.val = a then 1 else 0)

def xi (K : Type) [CommRing K] : Space K := ∑ i, rv K (-e i)

def charge {K : Type} [CommRing K] (a : L) (h : I → K) : K :=
  ∑ i, (ip a (e i) : K) * h i

def theta : L := ![4,2,3,2,3,2,1]
def base (i : I) : L := if i = 6 then -theta else e i
def level (a : L) : ℤ := ht a - 18 * a 6
def out (a : L) : Prop := Rt a ∧ a 6 = 1
def table (S : Finset L) : Prop := ∀ a : L, a ∈ S ↔ out a
def f (K : Type) [CommRing K] : Space K := ∑ i : Fin 6, rv K (-e i.castSucc)
def rad {K : Type} [CommRing K] (S : Finset L) (l : L → K) : Space K :=
  ∑ a ∈ S, l a • rv K a
def top {K : Type} [CommRing K] (n : Space K) : Prop :=
  n.1 = 0 ∧ ∀ a, ¬out a → coord n a = 0

def delta : L := ![2,1,1,0,2,2,1]
def kappa : L := e 6 + delta + theta
def eps (r : ℕ) : L := if r = 0 then 0 else if r = 1 then e 6 else e 6 + delta
def mu (d : ℕ) : L := -((d / 3 : ℕ) • kappa) - eps (d % 3)
def levi (a : L) : Prop := Rt a ∧ a 6 = 0

end ERL
