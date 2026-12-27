import Mathlib

theorem Conjectures.MolsTen.UnimodularProportionalityUnitScalar : (∀ (R ι : Type) [CommSemiring R] (x y : ι → R), Ideal.span (Set.range x) = ⊤ → Ideal.span (Set.range y) = ⊤ → ((∃ u : Rˣ, u • x = y) ↔ ∀ i j, x i * y j = x j * y i) ∧ ∀ (S : Type) [CommSemiring S] (f : R →+* S), Function.Injective f → ((∃ u : Sˣ, u • (f ∘ x) = f ∘ y) ↔ ∃ u : Rˣ, u • x = y)) := by
  intro R ι _ x y hx hy
  have cross (S : Type) [CommSemiring S] (a b : ι → S)
      (h : ∃ u : Sˣ, u • a = b) : ∀ i j, a i * b j = a j * b i := by
    obtain ⟨u, rfl⟩ := h
    intro i j
    change a i * (u.val * a j) = a j * (u.val * a i)
    ac_rfl
  have back (h : ∀ i j, x i * y j = x j * y i) : ∃ u : Rˣ, u • x = y := by
    have one : (1 : R) ∈ Submodule.span R (Set.range x) := by
      change (1 : R) ∈ Ideal.span (Set.range x)
      rw [hx]
      exact Submodule.mem_top
    have lin : ∃ a : R, ∀ j, a * x j = 1 * y j := by
      refine Submodule.span_induction (p := fun r _ => ∃ a : R, ∀ j, a * x j = r * y j)
        ?_ ?_ ?_ ?_ one
      · rintro _ ⟨i, rfl⟩
        exact ⟨y i, fun j => (mul_comm _ _).trans (h i j).symm⟩
      · exact ⟨0, fun j => by simp⟩
      · rintro r s _ _ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a+b, fun j => by rw [add_mul, ha, hb, add_mul]⟩
      · rintro c r _ ⟨a, ha⟩
        exact ⟨c*a, fun j => by rw [mul_assoc, ha, smul_eq_mul, mul_assoc]⟩
    obtain ⟨a, ha⟩ := lin
    simp only [one_mul] at ha
    have le : Ideal.span (Set.range y) ≤ Ideal.span ({a} : Set R) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨x j, (ha j).symm⟩
    rw [hy] at le
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_top.mp (top_unique le)
    exact ⟨u, funext ha⟩
  refine ⟨⟨cross R x y, back⟩, ?_⟩
  intro S _ f hf
  constructor
  · intro h
    apply back
    intro i j
    apply hf
    rw [map_mul, map_mul]
    exact cross S (f ∘ x) (f ∘ y) h i j
  · rintro ⟨u, hu⟩
    refine ⟨Units.map f.toMonoidHom u, ?_⟩
    funext i
    change f u.val * f (x i) = f (y i)
    rw [← map_mul]
    exact congrArg f (congrFun hu i)
