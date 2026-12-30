import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace FourD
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
def S (F : Finset V) (a : ℕ) := J D a (extOut D F)
variable (r T H : ℕ)
def B4 (F : Finset V) : Prop :=
        ∀ (i : ℕ), 1 ≤ i → i ≤ T →
          i * r - 1 ≤ (J D i (extOut D F)).card + A w i (extOut D F) ∧
          (J D i (extOut D F)).card + P D M i (extOut D F) ≤ i * r - 1 + H
def presc (F E : Finset V) (p : ℕ) : Prop :=
        1 ≤ p ∧ p ≤ T - 1 ∧ w (extOut D F) (p + 1) = some E
