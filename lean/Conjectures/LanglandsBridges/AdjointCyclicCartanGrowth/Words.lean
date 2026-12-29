import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical
namespace ACG

def sgn (K : Type) [Field K] (n : ℕ) : K := (-1 : K) ^ (n-1)

variable {A K : Type} [Field K]

def del (K : Type) [Field K] (n : ℕ) (f : List A → K) (w : List A) : K :=
  f w - sgn K n * f (w.rotate 1)

def graph (N : A → A → Prop) (f : List A → K) : Prop :=
  ∀ (l : List A) (a b : A) (r : List A), N a b →
    f (l ++ a :: b :: r) + f (l ++ b :: a :: r) = 0

def tail (N : A → A → Prop) (g : List A → K) : Prop :=
  ∀ x : A, graph N (fun w => g (x :: w))

def cycsum (K : Type) [Field K] (n : ℕ) (g : List A → K) : Prop :=
  ∀ w : List A, w.length = n →
    ∑ i ∈ Finset.range n, sgn K n ^ i * g (w.rotate i) = 0

def deg (n : ℕ) (f : List A → K) : Prop := ∀ w, f w ≠ 0 → w.length = n

def sing (n : ℕ) (f : List A → K) : Prop := ∀ w, f w = sgn K n * f (w.rotate 1)

def normal (N : A → A → Prop) (w : List A) := w.IsChain (fun a b => ¬ N a b)
def closed (N : A → A → Prop) (w : List A) := ∀ i : ℕ, normal N (w.rotate i)
def standard (N : A → A → Prop) (w : List A) := w.IsChain N

structure Poset (N : A → A → Prop) : Prop where
  trans : ∀ {x y z}, N x y → N y z → N x z
  antisymm : ∀ {x y}, N x y → N y x → x = y

variable [DecidableEq A]

def exactSupport (n : ℕ) (S : Finset A) (g : List A → K) : Prop :=
  ∀ w, g w ≠ 0 → w.length = n ∧ w.toFinset = S

def linked (N : A → A → Prop) (S : Finset A) (x y : A) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ N x y ∧ ¬ N y x

def connected (N : A → A → Prop) (S : Finset A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (linked N S) x y

def universal (N : A → A → Prop) (S : Finset A) :=
  ∀ x, x ∉ S → ∀ y, N x y ∨ N y x

end ACG
