import Mathlib

theorem Conjectures.AiFoundations.FiniteStaircaseSeparation : (by
  classical
  exact ∀ (I : Type) (s : Finset I) (x z u v : I → ℤ) (n t : ℤ),
    0 ≤ t → (∀ j ∈ s, z j ≤ n) →
    ((∀ i ∈ s, ∀ j ∈ s, t < max 0 (n-x i-z j) + max 0 (v j-u i)) ↔
    ∃ h : ℤ → ℤ, Antitone h ∧
      (∀ y, h y = -t ∨ ∃ i ∈ s, h y = x i+1) ∧
      (∀ i ∈ s, x i < h (u i)) ∧
      ∀ j ∈ s, ∀ y, v j-t ≤ y → y ≤ v j → h y+y-v j ≤ n-t-z j)) := by
  classical
  intro I s x z u v n t ht hz
  constructor
  · intro H
    let A := fun y : ℤ => insert (-t) ((s.filter (fun i => y ≤ u i)).image (fun i => x i + 1))
    have ne (y) : (A y).Nonempty := ⟨-t, Finset.mem_insert_self _ _⟩
    let h := fun y => (A y).max' (ne y)
    have mem (y) : h y = -t ∨ ∃ i ∈ s, y ≤ u i ∧ h y = x i+1 := by
      have hh : h y ∈ A y := Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact .inl hh
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hh
      exact .inr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,e.symm⟩
    refine ⟨h,?_,?_,?_,?_⟩
    · intro y y' hy
      apply Finset.le_max'
      rcases mem y' with e|⟨i,hi,hui,e⟩
      · exact Finset.mem_insert.mpr (.inl e)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,hy.trans hui⟩,e.symm⟩))
    · intro y
      exact (mem y).imp_right (fun ⟨i,hi,_,e⟩ => ⟨i,hi,e⟩)
    · intro i hi
      have h1 : x i + 1 ≤ h (u i) := Finset.le_max' (A (u i)) (x i + 1)
        (Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl⟩,rfl⟩)))
      omega
    · intro j hj y hy hy'
      have := hz j hj
      rcases mem y with e|⟨i,hi,hui,e⟩
      · omega
      · have := H i hi j hj
        omega
  · rintro ⟨h,hh,_,hx,hz'⟩ i hi j hj
    by_contra! bad
    let y := min (u i) (v j)
    have h1 := hh (show y ≤ u i from min_le_left _ _)
    have h2 := hx i hi
    have h3 := hz' j hj y (by unfold y; omega) (min_le_right _ _)
    unfold y at *
    omega
