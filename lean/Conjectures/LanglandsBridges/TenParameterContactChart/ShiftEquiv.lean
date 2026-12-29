import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeOrder
import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedBind

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable {R : Type} [CommRing R] {t : Fin 57} {wt wt' : I → ℕ} {c : A R}

private theorem shift_hom (hc : Hom wt c 0 (wt (.inr t))) (i : I) :
    Hom wt (shift t c i) 0 (wt i) := by
  unfold shift
  split
  · rename_i h
    subst i
    exact hc.add (Hom.X _ _)
  · exact Hom.X _ _

private theorem shift_cancel (hc : Correction wt t c) (i : I) :
    bind₁ (shift t (-c)) (shift t c i) = X i ∧
      bind₁ (shift t c) (shift t (-c) i) = X i := by
  have h (d : A R) : bind₁ (shift t d) c = c := hc.2 _ fun _ hi => shift_eq d hi
  by_cases he : i = .inr t
  · subst i
    rw [show shift t c (.inr t) = c + X (.inr t) from ite_eq_left rfl,
      show shift t (-c) (.inr t) = -c + X (.inr t) from ite_eq_left rfl,
      map_add, map_add, map_neg, h, h, bind₁_X_right, bind₁_X_right]
    simp [shift]
  · rw [shift_eq c he, shift_eq (-c) he, bind₁_X_right, bind₁_X_right,
      shift_eq c he, shift_eq (-c) he]
    exact ⟨rfl, rfl⟩

theorem shift_equiv (τ : Fin 128 ≃ Fin 128) (π : Fin 57 ≃ Fin 57)
    (hw : ∀ i, wt (Equiv.sumCongr τ π i) = wt' i) (hc : Correction wt t c) :
    ∃ f g : I → A R, (∀ i, Hom wt (f i) 0 (wt' i)) ∧ (∀ i, Hom wt' (g i) 0 (wt i)) ∧
      (∀ i, f (.inl i) = X (.inl (τ i))) ∧ (∀ i, g (.inl i) = X (.inl (τ.symm i))) ∧
      (∀ i, bind₁ g (f i) = X i ∧ bind₁ f (g i) = X i) ∧
      ∀ i, f (.inr i) = shift t c (.inr (π i)) := by
  let ρ := Equiv.sumCongr τ π
  let f : I → A R := fun i => shift t c (ρ i)
  let y : I → A R := fun i => X (ρ.symm i)
  let g : I → A R := fun i => bind₁ y (shift t (-c) i)
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro i
    rw [← hw i]
    exact shift_hom hc.1 (ρ i)
  · intro i
    apply (shift_hom hc.1.neg i).bind_with
    intro j _
    have hy : wt' (ρ.symm j) = wt j := by
      rw [← hw]
      exact congrArg wt (ρ.apply_symm_apply j)
    rw [← hy]
    exact Hom.X _ _
  · intro i
    exact shift_eq _ (show Sum.inl (τ i) ≠ (.inr t : I) by simp)
  · intro i
    dsimp only [g]
    rw [shift_eq _ (by simp), bind₁_X_right]
    rfl
  · intro i
    have hy : (fun j => bind₁ f (y j)) = shift t c := by
      funext j
      dsimp only [y]
      rw [bind₁_X_right]
      exact congrArg (shift t c) (ρ.apply_symm_apply j)
    constructor
    · change bind₁ (fun j => bind₁ y (shift t (-c) j)) (shift t c (ρ i)) = _
      rw [← bind₁_bind₁, (shift_cancel hc _).1, bind₁_X_right]
      exact congrArg X (ρ.symm_apply_apply i)
    · change bind₁ f (bind₁ y (shift t (-c) i)) = _
      rw [bind₁_bind₁, hy]
      exact (shift_cancel hc i).2

end TC.Change
