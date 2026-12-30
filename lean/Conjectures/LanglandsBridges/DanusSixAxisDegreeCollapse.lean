import Mathlib

theorem Conjectures.LanglandsBridges.DanusSixAxisDegreeCollapse : (by
  classical
  exact
    ∀ (k : Type) [Field k] (V W : ℤ → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
      (s j : ℤ) (f : ∀ i, V (i-s) →ₗ[k] W i)
      (g : ∀ i, W i →ₗ[k] V (i-s-1)),
      (∀ i, Function.Injective (f i) ∧ Function.Exact (f i) (g i) ∧
        Function.Surjective (g i)) →
      (∀ i, i ≠ j → Subsingleton (W i)) →
      (∀ i, Subsingleton (V i)) ∧ (∀ i, Subsingleton (W i))) := by
  intro k _ V W _ _ _ _ s j f g h hw
  have hv (i : ℤ) : Subsingleton (V i) := by
    by_cases he : i+s = j
    · haveI := hw (i+s+1) (by omega)
      have H : Subsingleton (V (i+s+1-s-1)) := Function.Surjective.subsingleton (h (i+s+1)).2.2
      rwa [show i+s+1-s-1=i by omega] at H
    · haveI := hw (i+s) he
      have H : Subsingleton (V (i+s-s)) := Function.Injective.subsingleton (h (i+s)).1
      rwa [add_sub_cancel_right] at H
  refine ⟨hv,fun i => ?_⟩
  haveI := hv (i-s-1)
  haveI := hv (i-s)
  apply (subsingleton_iff_forall_eq (0 : W i)).mpr
  intro x
  obtain ⟨y,rfl⟩ := (h i).2.1 x |>.mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0,map_zero]
