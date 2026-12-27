import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.SymmetricBilinearDiagSpanningImage : ∀ (R E G N : Type) [CommSemiring R] [AddCommMonoid E] [Module R E] [AddZeroClass G] [AddCommGroup N] [Module R N] (B D : E →ₗ[R] E →ₗ[R] N), (∀ x y, B x y = B y x) → (∀ x y, D x y = D y x) → Function.Injective (fun z : N => z + z) → ∀ p : G →+ E, Submodule.span R (Set.range p) = ⊤ → (∀ x, B (p x) (p x) = D (p x) (p x)) → B = D := by
  intro R E G N _ _ _ _ _ _ B D symmB symmD h2 p hs hd
  apply LinearMap.ext_on hs
  rintro _ ⟨x, rfl⟩
  apply LinearMap.ext_on hs
  rintro _ ⟨y, rfl⟩
  apply h2
  have h := hd (x + y)
  simp only [map_add, LinearMap.add_apply, hd x, hd y, symmB (p y) (p x),
    symmD (p y) (p x)] at h
  simp only [add_assoc] at h
  have h' := add_left_cancel h
  simp only [← add_assoc] at h'
  exact add_right_cancel h'
