import Mathlib

noncomputable section
open scoped Classical
namespace EIC

abbrev I := Fin 8
abbrev L := I → ℤ

def D (a b : L) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

def e (i : I) : L := fun j => if i = j then 1 else 0
abbrev Rt (a : L) : Prop := D a a = 1
abbrev Root := {a : L // Rt a}

def ip (a b : L) := D a b + D b a
def refl (a b : L) := b - ip a b • a
def ht (a : L) := ∑ i, a i
def wt (κ : I → ℕ) (a : L) := ∑ i, a i * (κ i : ℤ)
def beta : L := ![3,2,2,1,2,1,0,0]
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

def cut {K : Type} [CommRing K] (κ : I → ℕ) (d : ℤ) (v : Space K) : Prop :=
  ∀ a : L, Rt a → d < wt κ a → coord v a = 0

end EIC
