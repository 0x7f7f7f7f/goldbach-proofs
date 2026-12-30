import Mathlib

theorem Conjectures.SampleCompression.GoodTripleForcing : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Aug (X : Type) (H : Set (X → Bool)) (a : X → Bool) : Set (X → Bool) :=
    {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}
  let Above {X : Type} (a h : X → Bool) (D : Finset X) := ∀ x ∈ D, h x ≠ a x
  let Triple (X : Type) (H : Set (X → Bool)) (a : X → Bool) :=
    ∀ D : Finset X, D.card = 3 → (∃ h ∈ H, Above a h D) →
      ∃ x ∈ D, ∀ h ∈ H, (∀ y ∈ D, y ≠ x → h y ≠ a y) → h x ≠ a x
  exact ∀ (X : Type) (H : Set (X → Bool)) (a : X → Bool),
    vc X (Aug X H a) 2 → Triple X H a) := by
  classical
  intro vc Aug Above Triple X H a v D d m
  obtain ⟨h,r,w⟩ := m
  by_contra bad
  have same (p q b : Bool) (u : p ≠ b) (z : q ≠ b) : p = q := by
    cases p <;> cases q <;> cases b <;> first | rfl | contradiction
  have s : ∀ f : X → Bool, ∃ g, (g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y) ∧
      ∀ x ∈ D, g x = f x := by
    intro f
    let E := D.filter fun x => f x ≠ a x
    have sub : E ⊆ D := Finset.filter_subset _ _
    by_cases u : E.card ≤ 1
    · by_cases z : E.Nonempty
      · obtain ⟨x,j⟩ := z
        refine ⟨fun y => if y = x then !a y else a y,Or.inr (Or.inr ⟨x,rfl⟩),?_⟩
        intro y l
        change (if y = x then !a y else a y) = f y
        by_cases e : y = x
        · subst y
          rw [if_pos rfl]
          exact same _ _ (a x) (by cases a x <;> decide) (Finset.mem_filter.mp j).2
        · rw [if_neg e]
          by_contra ne
          exact e (Finset.card_le_one.mp u _ (Finset.mem_filter.mpr ⟨l,Ne.symm ne⟩) _ j)
      · refine ⟨a,Or.inr (Or.inl rfl),?_⟩
        intro y l
        by_contra ne
        exact z ⟨y,Finset.mem_filter.mpr ⟨l,Ne.symm ne⟩⟩
    · by_cases z : ∃ x ∈ D, f x = a x
      · obtain ⟨x,j,e⟩ := z
        have one : (D \ E).card ≤ 1 := by rw [Finset.card_sdiff_of_subset sub];omega
        have ix : x ∈ D \ E := Finset.mem_sdiff.mpr ⟨j,fun q => (Finset.mem_filter.mp q).2 e⟩
        have t : ¬ (∀ g ∈ H, (∀ y ∈ D, y ≠ x → g y ≠ a y) → g x ≠ a x) :=
          fun p => bad ⟨x,j,p⟩
        push Not at t
        obtain ⟨g,q,b,c⟩ := t
        refine ⟨g,Or.inl q,?_⟩
        intro y l
        by_cases e' : y = x
        · subst y
          exact c.trans e.symm
        · apply same _ _ (a y) (b y l e')
          intro p
          exact e' (Finset.card_le_one.mp one _ (Finset.mem_sdiff.mpr ⟨l,fun i => (Finset.mem_filter.mp i).2 p⟩) _ ix)
      · exact ⟨h,Or.inl r,fun y l => same _ _ _ (w y l) (fun e => z ⟨y,l,e⟩)⟩
  have le := v D s
  omega
