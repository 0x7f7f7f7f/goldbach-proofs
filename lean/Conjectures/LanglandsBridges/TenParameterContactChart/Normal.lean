import Conjectures.LanglandsBridges.TenParameterContactChart.BasicTail

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC
variable {R : Type} [CommRing R]

def Normal (wt : I → ℕ) (H : A R) : Prop :=
  ∃ (f g : I → A R) (σ : (Fin 2 ⊕ Fin 55) ≃ Fin 57) (c : Fin 10 → Fin 128)
    (r s : R) (M : Matrix (Fin 55) (Fin 55) R),
      weight wt f ∧ weight wt g ∧ IsUnit r ∧ IsUnit s ∧ IsUnit M.det ∧ M.transpose = M ∧
      (∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i) ∧
      wt (Sum.inr (σ (Sum.inl 0))) = 6 ∧ wt (Sum.inr (σ (Sum.inl 1))) = 10 ∧
      Function.Injective c ∧
      (∀ j, wt (Sum.inl (c j)) + 6 * a j + 10 * b j = 30) ∧
      let q := fun j => f (Sum.inl (c j))
      let x := f (Sum.inr (σ (Sum.inl 0)))
      let y := f (Sum.inr (σ (Sum.inl 1)))
      let U := fun j => f (Sum.inr (σ (Sum.inr j)))
      H = (∑ i, ∑ j, MvPolynomial.C (M i j) * U i * U j) +
        poly (MvPolynomial.C r) (MvPolynomial.C s) q x y

end TC
