import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] (D : V → V → Prop)
def row (x : V) := Finset.univ.filter (D x)
def walk (t : ℕ) (x y : V) : Prop :=
      ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))
def cycle (len : ℕ) : Prop :=
      ∃ f : Fin len → V, Function.Injective f ∧
        ∀ i, D (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
def J D (i : ℕ) (Z : Finset V) :=
      Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk D t z v)
def L (i : ℕ) (Z : Finset V) := J D i Z \ J D (i - 1) Z
def extOut (S : Finset V) :=
      Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)
variable (M : Finset (Finset V)) (w : Finset V → ℕ → Option (Finset V))
def P (i : ℕ) (Z : Finset V) :=
      (M.filter (fun F => F ⊆ J D (i - 1) Z)).card
def validWit : Prop :=
        (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → w Z j = some F →
          F ∈ M ∧ F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) ∧
        (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
          (∃ F ∈ M, F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) → (w Z j).isSome = true)
def A (i : ℕ) (Z : Finset V) :=
        ((Finset.Icc 2 i).filter (fun j => (w Z j).isSome = true)).card

variable (q r T H C : ℕ)
def u (i : ℕ) (Z : Finset V) : ℤ :=
  ((J D i Z).card : ℤ) + (A w i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)
def surplus : Prop :=
  ∀ (Z : Finset V), 1 ≤ Z.card → Z.card ≤ r →
    ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ T+1 →
      0 ≤ u D w r i Z ∧ min (H : ℤ) (u D w r i Z) ≤ u D w r j Z

def X (j : ℕ) (Z : Finset V) :=
  (L D j Z).filter (fun v => ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V,
    f 0 = v ∧ f t ∈ J D (j - 1) Z ∧
    (∀ idx ≤ t, f idx ∈ J D j Z) ∧ ∀ idx < t, D (f idx) (f (idx + 1)))
def G (j : ℕ) (Z : Finset V) := L D j Z \ X D j Z
def early : Prop :=
  ∀ (Z : Finset V), Z.card = r - 1 →
    (∀ j ∈ Finset.Icc 1 (q / 20 + 1), (L D j Z).card ≤ r + H) →
    (∀ j ∈ Finset.Icc 1 (q / 20),
      (X D j Z).card + r ≤ (L D j Z).card + 9 ∧
      r ≤ (G D j Z).card + 9 ∧
      (∀ x ∈ G D j Z, row D x ⊆ G D j Z ∪ L D (j + 1) Z) ∧
      r - 1 ≤ (L D (j + 1) Z).card) ∧
    (∀ j ∈ Finset.Icc 1 (q / 20 + 1),
      u D w r j Z = (∑ k ∈ Finset.Icc 2 j, max (0 : ℤ) (((L D k Z).card : ℤ) - (r : ℤ))))

def retained (F : Finset V) : Prop :=
  (J D T (extOut D F)).card + P D M T (extOut D F) < T*r - 1 + H

def reach (x z : V) (t : ℕ) := ∃ n ∈ Icc 1 t, walk D n x z

def checkLayers (B : Finset V) (i : ℕ) : Prop :=
  (∀ j ∈ Icc 1 (i+1), (L D j B).card ≤ r+H) ∧
  (∀ j ∈ Icc 1 i, r ≤ (G D j B).card + 9 ∧
    (∀ x ∈ G D j B, row D x ⊆ G D j B ∪ L D (j+1) B) ∧
    r-1 ≤ (L D (j+1) B).card) ∧
  (∑ j ∈ Icc 1 i, ((L D (j+1) B).card - r)) ≤ H

def Safe : Prop :=
  ∀ U : Finset V, U.Nonempty → ∀ d : ℕ, 1 ≤ d → d ≤ q+1 →
    (∀ x ∈ U, d ≤ (row D x ∩ U).card) → q*d+1 ≤ U.card
end SparseD
