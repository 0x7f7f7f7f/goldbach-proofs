import Mathlib

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC

abbrev I := Fin 128 ⊕ Fin 57
abbrev A (R : Type) [CommRing R] := MvPolynomial I R
abbrev L := Fin 8 → ℤ

def e (i j : Fin 8) : ℤ := if j = i then 1 else 0
def θ : L := ![6,3,4,2,5,4,3,2]
def B (a b : L) : ℤ := (∑ i, a i * b i) - a 0 * b 1 -
  a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
def pos (a : L) := B a a = 1 ∧ ∀ i, 0 ≤ a i
def ht (a : L) := (∑ i, a i).toNat

def a : Fin 10 → ℕ := ![0,1,2,3,0,1,2,3,0,1]
def b : Fin 10 → ℕ := ![0,0,0,0,1,1,1,1,2,2]
def poly {T : Type} [CommRing T] (r s : T) (q : Fin 10 → T) (x y : T) :=
  r * x ^ 5 + s * y ^ 3 + ∑ j, q j * x ^ a j * y ^ b j

variable {R : Type} [CommRing R]

def weight (wt : I → ℕ) (f : I → A R) : Prop :=
  (∀ i, ∀ m ∈ (f i).support, (∑ j, wt j * m j) = wt i) ∧
  (∀ i, ∀ m ∈ (f (Sum.inl i)).support, ∀ j, m (Sum.inr j) = 0)

def d (i : Fin 128) : A R := X (Sum.inl i)
def v (i : Fin 57) : A R := X (Sum.inr i)
def step (γ : Fin 57 → L) (p : (Fin 8 → A R) × (L → A R)) (i : Fin 57) :=
  let α := γ i
  let z := v (R := R) i
  let h := ∑ j, ((B α (e j) + B (e j) α : ℤ) : A R) * p.1 j
  ((fun j : Fin 8 => p.1 j - z * p.2 (-α) * (α j : A R)),
   (fun β : L => if B β β = 1 then p.2 β +
     (if β = α then z ^ 2 * p.2 (-α) - z * h else 0) +
     (if B (β - α) (β - α) = 1 then
       (if B α (β - α) % 2 = 0 then z else -z) * p.2 (β - α)
      else 0) else 0))
def act (γ : Fin 57 → L) : (Fin 8 → A R) × (L → A R) :=
  (List.finRange 57).reverse.foldl (step γ) (0,fun t => if t = -θ then 1 else 0)

def field (β : Fin 120 → L) (p : (Fin 8 → A R) × (L → A R)) : A R :=
  (∑ i : Fin 8, (d (Fin.castAdd 120 i) * p.1 i + p.2 (e i))) +
    (∑ i : Fin 120, d (Fin.natAdd 8 i) * p.2 (-(β i)))

def potential (β : Fin 120 → L) (γ : Fin 57 → L) : A R := field β (act γ)

end TC
