import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTInterface

open Finset
open scoped Classical

namespace HT01.Lift
open Finset BinaryTiles
open scoped Classical

def level (n : ℕ) (j : ℤ) : Words :=
  (range (2^n)).filter fun x => (wt n x : ℤ) = j

def sw (R V : Words) (b : Bool) (X : Words) : Words :=
  if b then (X \ V) ∪ R else X

def input (n : ℕ) (j : ℤ) (R V H : Words) (C : Bool → Words)
    (c b : Bool) : Words :=
  sw R V b ((ball n j \ H) ∪ C c)

structure Data (n : ℕ) (j : ℤ) (U R V H : Words) (C : Bool → Words) : Prop where
  upper : U ⊆ level n (j+1)
  residual : R ⊆ U
  protectedRank : V ⊆ level n j
  holes : H ⊆ level n j
  free : Disjoint H V
  cover : C false ∪ C true = U \ R
  separate : Disjoint (C false) (C true)

def Realizes (n : ℕ) (j : ℤ) (U R V : Words) (Z : Bool → Bool → Words) : Prop :=
  ∃ (H : Words) (C : Bool → Words), Data n j U R V H C ∧
    ∀ c b, sortBits n (input n j R V H C c b) = Z c b

def Sol (n : ℕ) (j : ℤ) (U R V : Words) : Prop :=
  Realizes n j U R V (fun _ b => sw R V b (ball n j))

def forkOut (F G : Bool → Bool → Words) (c b : Bool) : Words :=
  merge (F c b ∪ G c b) (F c b ∩ G c b)


def liftCol (l v : ℕ) (S : Words) : Words :=
  S.image fun r => 2^l*v+r

def patch (t l v : ℕ) (i : ℤ) (S : Words) : Words :=
  (ball (t+l) ((wt t v : ℤ)+i) \ liftCol l v (ball l i)) ∪ liftCol l v S


inductive Ready (t v : ℕ) : ℕ → ℤ → Words → Prop where
  | stop {l : ℕ} {i : ℤ} {U : Words} (hi : i < -1)
      (h : Sol (t+l) ((wt t v : ℤ)+i) U ∅ ∅) :
      Ready t v l i U
  | leaf {i : ℤ} {U : Words}
      (h : Sol t ((wt t v : ℤ)+i) U
        (if i = -1 then {v} else ∅) (if i = 0 then {v} else ∅)) :
      Ready t v 0 i U
  | branch {l : ℕ} {i : ℤ} {U : Words}
      (h₀ : Ready t v l i (sectionAt U 0))
      (h₁ : Ready t v l (i-1) (sectionAt U 1)) :
      Ready t v (l+1) i U


def onesWord (h : ℕ) := 2^h - 1


def firstMiss (h z : ℕ) := 2^z * (onesWord h - 1)
def secondMiss (h z : ℕ) := 2^z * (onesWord h - 2)
def survivor (h z : ℕ) (c : Bool) :=
  if c then firstMiss h z else secondMiss h z

def exposed (h z : ℕ) (U : Words) : Prop :=
  Realizes (h+z) ((h : ℤ)-2) U ∅ ∅
    (fun c _ => insert (survivor h z c) (ball (h+z) ((h : ℤ)-2)))


def pool (δ n : ℕ) (a : ℤ) : Words :=
  (level n a).filter fun x => δ = 0 ∨ height n x < 2*a - n + δ

def word : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, A, B =>
    if 0 < B ∧ A &&& (B-1) = 0 then 2 * word n A (B-1)
    else 2 * word n (A-1) B + 1

def P (δ A B : ℕ) : Prop :=
  let n := A+B-δ
  let a := (A : ℤ)-δ
  Sol n (a-1) (pool δ n a)
    (if A &&& B = 0 then {word n A B} else ∅) ∅

def G (δ A B : ℕ) : Prop :=
  let n := A+B-δ
  let a := (A : ℤ)-δ
  Sol n a (pool δ n (a+1)) ∅ {word n A B}


def PDomain (δ A B : ℕ) : Prop :=
  (δ = 0 ∧ B ≤ A) ∨ (δ = 4 ∧ 11 ≤ A ∧ B < A)


def GDomain (δ A B : ℕ) : Prop :=
  PDomain δ A B ∧ B < A ∧ Even A ∧ Even B ∧ A &&& B = 0

def Seven : Prop := (∀ B : ℕ, 4 ≤ B → B ≤ 9 → P 4 11 B) ∧ P 4 12 4

def Paired (δ : ℕ) : Prop :=
  (∀ A B, PDomain δ A B → P δ A B) ∧
  (∀ A B, GDomain δ A B → G δ A B)

end HT01.Lift
