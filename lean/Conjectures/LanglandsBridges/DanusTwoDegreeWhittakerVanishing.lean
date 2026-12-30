import Mathlib

theorem Conjectures.LanglandsBridges.DanusTwoDegreeWhittakerVanishing : (by
  classical
  exact
    ∀ (k : Type) [Field k] (V H : ℤ → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
      (A B : Type) [AddCommGroup A] [Module k A] [Nontrivial A]
      [AddCommGroup B] [Module k B] [Nontrivial B] (d : ℤ),
      (∀ i, Nonempty (H i ≃ₗ[k]
        (TensorProduct k (V i) A × TensorProduct k (V (i-1)) B))) →
      (∀ i, i ≠ d → Subsingleton (H i)) →
      ∀ i, Subsingleton (V i) ∧ Subsingleton (H i)) := by
  classical
  intro k _ V H _ _ _ _ A B _ _ _ _ _ _ d he hh
  have hv (i : ℤ) : Subsingleton (V i) := by
    by_contra! hn
    letI : Nontrivial (V i) := hn
    by_cases e : i = d
    · obtain ⟨f⟩ := he (i+1)
      have h := hh (i+1) (by omega)
      have h' := f.surjective.subsingleton
      rw [add_sub_cancel_right] at h'
      exact not_subsingleton _ h'
    · obtain ⟨f⟩ := he i
      have h := hh i e
      exact not_subsingleton _ f.surjective.subsingleton
  intro i
  have h1 := hv i
  have h2 := hv (i-1)
  obtain ⟨f⟩ := he i
  exact ⟨h1,f.injective.subsingleton⟩
