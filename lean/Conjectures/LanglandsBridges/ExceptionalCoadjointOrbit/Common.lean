import Mathlib

noncomputable section
open scoped Classical
namespace ECO

abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev Slot (r n : ℕ) := Fin r ⊕ (Bool × Fin n)
variable {p r n : ℕ}

def len (p : ℕ) (i : Fin r) := if p = 2 ∧ i.val = 1 then (3 : ℤ) else 1
def edge (i j : Fin r) :=
  (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
  (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)
def B (p : ℕ) (x y : Vec r) : ℤ :=
  (∑ i, len p i * x i * y i) -
  (∑ i : Fin r, ∑ j : Fin r, if edge i j then len p j * x i * y j else 0)
def ht (x : Vec r) := ∑ i, x i
def e (i : Fin r) : Vec r := fun j => if i = j then 1 else 0
def Good (p : ℕ) (a : Fin n → Vec r) : Prop :=
  Function.Injective a ∧ (∀ v : Vec r, (v ∈ Set.range a ↔
    (∀ i, 0 ≤ v i) ∧ (B p v v = 1 ∨ (p = 2 ∧ B p v v = 3))))

variable (a : Fin n → Vec r)

def root : Slot r n → Vec r := Sum.elim (fun _ => 0)
    (fun t => if t.1 then a t.2 else -(a t.2))
def isRoot (v : Vec r) := v ∈ Set.range a ∨ -v ∈ Set.range a
def wt (i : Fin n) := (ht (a i)).toNat
def ow (j : Slot r n) := (1 - ht (root a j)).toNat

variable {S : Type} [CommRing S]

def step (p : ℕ) (i : Fin n) (t : S) : Matrix (Slot r n) (Slot r n) S :=
  let u := a i
  Matrix.of fun l j : Slot r n =>
    let v := root a j
    (if l = j then (1 : S) else 0) +
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : S) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q =>
              let z := u q * len p q / B p u u
              (-(z : S) * t)
          | Sum.inr _ => if root a l = u then t ^ 2 else 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : S := if B p u v % 2 = 0 then 1 else -1
          ∑ d ∈ Finset.Icc (1 : ℕ) 3,
            if root a l = v + d • u then sign * (Nat.choose (b + d) d : S) * t ^ d
            else 0

def gen (S : Type) [CommRing S] (p : ℕ) (i : Fin n) : Matrix (Slot r n) (Slot r n) S :=
  let u := a i
  Matrix.of fun l j : Slot r n =>
    let v := root a j
    match j with
    | Sum.inl q =>
        let z := (B p u (e q) + B p (e q) u) / len p q
        if root a l = u then -(z : S) else 0
    | Sum.inr _ =>
        if v = -u then
          (match l with
          | Sum.inl q => -(↑(u q * len p q / B p u u) : S)
          | Sum.inr _ => 0)
        else
          let b := ((Finset.range 3).filter (fun j =>
            isRoot a (v - (j + 1) • u))).card
          let sign : S := if B p u v % 2 = 0 then 1 else -1
          if root a l = v + (1 : ℕ) • u then sign * (Nat.choose (b + 1) 1 : S) else 0

def word (p : ℕ) (x : Fin n → S) := (List.ofFn (fun i => step a p i (x i))).prod

def xi (S : Type) [CommRing S] (j : Slot r n) : S := if ht (root a j) = 1 then 1 else 0

def phi (p : ℕ) (x : Fin n → S) (j : Slot r n) :=
  ∑ l : Slot r n, if ht (root a l) = 1 then word a p x l j - (if l = j then 1 else 0) else 0

def tangent (S : Type) [CommRing S] (p : ℕ) (i : Fin n) (j : Slot r n) :=
  ∑ l : Slot r n, xi a S l * gen a S p i l j

end ECO
