import Mathlib.RingTheory.Ideal.Span

section
namespace Pivot77

theorem pair {R : Type} [CommRing R] {x y F : R}
    (h : x ∈ Ideal.span ({y,F} : Set R)) : ∃ w z : R, y * w = x + F*z := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp h
  refine ⟨a, -b, ?_⟩
  rw [mul_comm y a, mul_neg, mul_comm F b, add_neg_cancel_right]

end Pivot77
end

section
namespace Pivot77

theorem include_gen {R : Type} [CommRing R] {x y u v F : R}
    (hu : IsUnit u) (h : F ∣ x * u - y * v) :
    x ∈ Ideal.span ({y, F} : Set R) := by
  let J := Ideal.span ({y, F} : Set R)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have hF : F ∈ J := Ideal.subset_span (by simp)
  apply (J.mul_unit_mem_iff_mem hu).mp
  simpa only [sub_add_cancel] using J.add_mem (J.mem_of_dvd h hF) (J.mul_mem_right v hy)

end Pivot77
end

theorem Conjectures.LanglandsBridges.DanusNodeSixPivotCongruence : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] (r b : I → R) (i : I) (F t : R) (D : ℕ),
      IsUnit (b i) → (∀ j, F ∣ r j * b i - r i * b j) →
      t^(2*D) ∈ Ideal.span (Set.range r) →
      Ideal.span (Set.range r) ⊔ Ideal.span ({F} : Set R) =
        Ideal.span ({r i,F} : Set R) ∧
        ∃ w z : R, r i * w = t^(2*D) + F*z) := by
  intro R I _ r b i F t D hu h ht
  have hr : Ideal.span (Set.range r) ≤ Ideal.span ({r i, F} : Set R) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Pivot77.include_gen hu (h j)
  refine ⟨le_antisymm (sup_le hr ?_) ?_, Pivot77.pair (hr ht)⟩
  · exact Ideal.span_mono (Set.subset_insert _ _)
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self i))
    · exact Submodule.mem_sup_right (Ideal.subset_span hx)
