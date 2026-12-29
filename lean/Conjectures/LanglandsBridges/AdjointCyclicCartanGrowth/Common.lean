import Mathlib

noncomputable section
open scoped Classical
namespace ACG

variable (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]

abbrev W (n : ℕ) := MultilinearMap (RingHom.id K) (fun _ : Fin n => V) K

def word (n : ℕ) (v : Fin n → V) : Module.Dual K (W K V n) where
  toFun f := f v
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {V} (X : Set V)

def rel (n : ℕ) := Submodule.span K {z : Module.Dual K (W K V n) |
  (∃ (v : Fin n → V) (i : Fin n), i.val + 1 < n ∧ v i ∈ X ∧
    v i = v (finRotate n i) ∧ z = word K V n v) ∨
  (∃ (v : Fin n → V) (d : ℕ), d ≤ n ∧
    z = word K V n v - ((-1 : K) ^ (d * (n-d))) •
      word K V n (v ∘ (finRotate n ^ d : Equiv.Perm (Fin n))))}

def c (n : ℕ) := Module.finrank K ((Module.Dual K (W K V n)) ⧸ rel K X n)

def T (n : ℕ) := Submodule.span K {f : W K V n |
  (∀ v : (Fin n → V), f (v ∘ finRotate n) = (-1 : K) ^ (n-1) * f v) ∧
  (∀ (v : Fin n → V) (i : Fin n), v i ∈ X →
    v i = v (finRotate n i) → f v = 0)}

def h (m : ℕ) := Module.finrank K (Submodule.span K
  (Set.range fun p : Fin m → Module.Dual K V => fun x : ↥X => ∏ i, p i x.val))

def hilbert (s : ℕ → ℕ) : PowerSeries ℝ :=
  (PowerSeries.mk (fun j => (-1 : ℝ) ^ j * (s j : ℝ)))⁻¹

def rate (s : ℕ → ℕ) : ℝ :=
  (sSup {t : ℝ | 0 ≤ t ∧ Summable (fun j : ℕ => |PowerSeries.coeff j (hilbert s)| * t ^ j)})⁻¹

def Est (R : ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    R ^ n ≤ 5 * (n : ℝ) * (f n : ℝ) ∧ 4 * (n : ℝ) * (f n : ℝ) ≤ 9 * R ^ n

def cone (U : Type) [LieRing U] [LieAlgebra K U] : Set U :=
  {x | x ≠ 0 ∧ ∀ y : U, ∃ a : K, ⁅x, ⁅x, y⁆⁆ = a • x}

abbrev V8 := LieAlgebra.e₈ K
def X8 := cone K (V8 K)

end ACG
