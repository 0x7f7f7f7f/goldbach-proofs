import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

abbrev Y := Fin 5 × Bool

def y (j : Y) : I :=
  if j.2 then ![26,25,24,23,22] j.1 else ![14,16,18,20,21] j.1

def bar (j : Y) : Y := (j.1, !j.2)

def tailSwap (j : Y) : Y := if j.1 = 4 then bar j else j

def X (i : I) : Prop := i ≠ 0 ∧ ∀ j : Y, i ≠ y j

instance (i : I) : Decidable (X i) := by unfold X; infer_instance

def Adj (p q : I) : Prop := p ≠ q ∧ ∀ r : I, ¬ tri p q r

instance (p q : I) : Decidable (Adj p q) := by unfold Adj; infer_instance

def Shift (r s p q : I) : Prop := ∀ i : J, wt r i - wt s i = wt p i - wt q i

instance (r s p q : I) : Decidable (Shift r s p q) := by unfold Shift; infer_instance

def e (K : Type) [Zero K] [One K] (i : I) : V K := Pi.single i 1

variable {K : Type} [Field K]

abbrev AutV (K : Type) [Field K] := V K ≃ₗ[K] V K

def Cubic (c : Cub K) : Prop :=
  (∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k) ∧
  (∀ x y z, form c x y z = form c y x z) ∧
  (∀ x y z, form c x y z = form c x z y)

def Stab (c : Cub K) (g : AutV K) : Prop :=
  ∀ x y z, form c (g x) (g y) (g z) = form c x y z

def Available (G : Subgroup (AutV K)) : Prop :=
  ∀ p q, Adj p q → ∀ t : K, ∃ g ∈ G,
    (∀ v : V K, g v p = v p + t * v q) ∧
    ∀ (r : I) (v : V K), (∀ s : I, Shift r s p q → v s = 0) → g v r = v r

def Torus (G : Subgroup (AutV K)) : Prop :=
  ∀ (i : J) (z : K), z ≠ 0 → ∃ g ∈ G, ∀ r : I, g (e K r) = z ^ wt r i • e K r

end MCV
