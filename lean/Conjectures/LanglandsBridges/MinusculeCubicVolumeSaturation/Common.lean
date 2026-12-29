import Mathlib

noncomputable section
open scoped Classical
namespace MCV

abbrev I := Fin 27
abbrev J := Fin 6
abbrev V (K : Type) := I → K
abbrev Mat (K : Type) := Matrix I I K
abbrev Word (n : ℕ) := Fin n → I
abbrev Cub (K : Type) := Word 3 → K
abbrev Ten (K : Type) (m n : ℕ) := Word m → Word n → K
abbrev Weights := I → J → ℤ

def wt : Weights :=
  ![![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, -1],
    ![1, 0, 0, 0, -1, 0],
    ![-1, 1, 1, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0],
    ![0, 1, -1, 1, 0, 0],
    ![1, -1, -1, 1, 0, 0],
    ![0, 1, 0, -1, 0, 0],
    ![-1, 0, 0, 1, 1, 0],
    ![1, -1, 0, -1, 0, 0],
    ![-1, 0, 1, -1, 1, 0],
    ![0, 0, 0, 1, -1, 1],
    ![0, 0, -1, 0, 1, 0],
    ![0, 0, 1, -1, -1, 1],
    ![0, 0, 0, 1, 0, -1],
    ![1, 0, -1, 0, -1, 1],
    ![0, 0, 1, -1, 0, -1],
    ![-1, 1, 0, 0, 0, 1],
    ![1, 0, -1, 0, 0, -1],
    ![0, -1, 0, 0, 0, 1],
    ![-1, 1, 0, 0, 1, -1],
    ![0, -1, 0, 0, 1, -1],
    ![0, 1, 0, 0, -1, 0],
    ![1, -1, 0, 0, -1, 0],
    ![-1, 0, 1, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0]]

def tri (i j k : I) : Prop := ∀ s, wt i s + wt j s + wt k s = 0

instance (i j k : I) : Decidable (tri i j k) := by unfold tri; infer_instance

def Ctn (i j : J) : ℤ :=
  if i = j then 2
  else if (i,j) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} : Finset (J × J)) ∨
    (j,i) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} : Finset (J × J)) then -1 else 0

def op (K : Type) [Zero K] [One K] (w : Weights) (i : J) (s : ℤ) : Mat K :=
  Matrix.of fun r t => if ∀ j, w r j = w t j + s * Ctn i j then 1 else 0

variable {K : Type} [CommRing K] {a b : ℕ}

def Inv (w : Weights) (F : Ten K a b) : Prop :=
  ∀ (i : J) (s : ℤ), (s = 1 ∨ s = -1) →
    ∀ (x : Word a) (y : Word b),
      (∑ j : Fin a, ∑ t : I, op K w i s (x j) t * F (Function.update x j t) y) =
      (∑ j : Fin b, ∑ t : I, op K w i s t (y j) * F x (Function.update y j t))

def Sym (C : Cub K) : Prop := ∀ (z : Word 3) (π : Equiv.Perm (Fin 3)), C (z ∘ π) = C z

def CubInv (C : Cub K) : Prop := Inv (a := 3) (b := 0) wt (fun x _ => C x)

def form (c : Cub K) (x y z : V K) : K :=
  ∑ i, ∑ j, ∑ k, c ![i,j,k] * x i * y j * z k

def alt (K : Type) [CommRing K] (z : Word 27) : K :=
  (Matrix.of (fun i j : I => if z i = j then (1 : K) else 0)).det

def liftMat (A : Mat K) (r x : Word a) : K := ∏ i, A (r i) (x i)

def act (A B : Mat K) (T : Ten K a b) : Ten K a b :=
  fun r s => ∑ x, ∑ y, T x y * liftMat A r x * liftMat B s y

def push (A : Mat K) (C : Cub K) : Cub K :=
  fun r => ∑ x, C x * liftMat A r x

def pair (A B : Mat K) (i j : I) : K :=
  ∑ k, A i k * B j k

def spanDisjoint (C D : Cub K) (m n : ℕ) (left right : Prop) : Submodule K (Ten K m n) :=
  Submodule.span K {f : Ten K m n |
    ∃ (r s t : ℕ)
      (u : ((Fin r × Fin 3) ⊕ Fin t) ≃ Fin m)
      (v : ((Fin s × Fin 3) ⊕ Fin t) ≃ Fin n),
      (left ∨ r = 0) ∧ (right ∨ s = 0) ∧
      ∀ x y, f x y =
        (∏ j : Fin r, C (fun i => x (u (Sum.inl (j,i))))) *
        (∏ j : Fin s, D (fun i => y (v (Sum.inl (j,i))))) *
        (∏ j : Fin t, if x (u (Sum.inr j)) = y (v (Sum.inr j)) then (1 : K) else 0)}

def padded (F : Ten K a b) (k l : ℕ)
    (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27)) (c d : K) :
    Ten K (a+k*27) (b+l*27) :=
  fun x y => F (fun i => x (p (Sum.inl i))) (fun i => y (q (Sum.inl i))) *
    (∏ j : Fin k, c * alt K (fun i => x (p (Sum.inr (j,i))))) *
    (∏ j : Fin l, d * alt K (fun i => y (q (Sum.inr (j,i)))))

end MCV
