import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

def GoodWeights (w : Weights) : Prop :=
  Function.Injective w ∧
  (∃ i : J, (i = 3 ∨ i = 5) ∧ ∃ r : I, ∀ j : J, w r j = if j = i then 1 else 0) ∧
  (∀ r : I, ∀ i : J, ∃ t : I, ∀ j : J, w t j = w r j - w r i * Ctn i j)

def Goal (A : ℕ) (K : Type) [Field K] (w : Weights) : Prop :=
  ∀ C D : Cub K, C ≠ 0 → D ≠ 0 →
    (∀ (z : Word 3) (π : Equiv.Perm (Fin 3)), C (z ∘ π) = C z ∧ D (z ∘ π) = D z) →
    Inv (a := 3) (b := 0) w (fun x _ => C x) →
    Inv (a := 0) (b := 3) w (fun _ y => D y) →
    ∀ (a b : ℕ) (F : Ten K a b), Inv w F →
      ∀ k l : ℕ, (k = 0 ∨ A * (a+b+1) ≤ k) →
        (l = 0 ∨ A * (a+b+1) ≤ l) → 0 < k+l →
        ∀ (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
          (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27))
          (c d : K), c ≠ 0 → d ≠ 0 →
          padded F k l p q c d ∈ spanDisjoint C D (a+k*27) (b+l*27) (0 < k) (0 < l)

end MCV
