import Mathlib

theorem Conjectures.LanglandsBridges.DanusPureImageRetract : (by
  classical
  exact
    ∀ (k A B C D : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
      [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
      (f : A →ₗ[k] B) (g : C →ₗ[k] D) (i : A →ₗ[k] C) (j : B →ₗ[k] D)
      (r : C →ₗ[k] A) (s : D →ₗ[k] B),
      (∀ x, r (i x) = x) → (∀ x, s (j x) = x) →
      (∀ x, g (i x) = j (f x)) → (∀ x, f (r x) = s (g x)) →
      ∃ (u : LinearMap.range f →ₗ[k] LinearMap.range g)
        (v : LinearMap.range g →ₗ[k] LinearMap.range f),
        (∀ x, (u x).val = j x.val) ∧ (∀ y, (v y).val = s y.val) ∧
        (∀ x, v (u x) = x) ∧
        (∀ y, u (v y) = y ↔ (∃ z, g (i z) = y.val))) := by
  intro k A B C D _ _ _ _ _ _ _ _ _ f g i j r s hri hsj hgi hfr
  let u : LinearMap.range f →ₗ[k] LinearMap.range g := j.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hgi x⟩)
  let v : LinearMap.range g →ₗ[k] LinearMap.range f := s.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨r x, hfr x⟩)
  have hu : ∀ x, (u x).val = j x.val := fun _ => rfl
  have hv : ∀ y, (v y).val = s y.val := fun _ => rfl
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    rw [hv, hu, hsj]
  · intro y
    constructor
    · intro h
      obtain ⟨z, hz⟩ := (v y).2
      refine ⟨z, ?_⟩
      rw [hgi, hz, ← hu, h]
    · rintro ⟨z, hz⟩
      apply Subtype.ext
      rw [hu, hv, ← hz, hgi, hsj]
