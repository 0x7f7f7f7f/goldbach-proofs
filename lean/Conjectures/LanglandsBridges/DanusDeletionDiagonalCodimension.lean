import Mathlib

theorem Conjectures.LanglandsBridges.DanusDeletionDiagonalCodimension : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (s : ℕ),
      let V := I → k
      let D := fun f : I → I => LinearMap.range
        (show V →ₗ[k] V from
          { toFun := fun x i => x (f i)
            map_add' := by intros; rfl
            map_smul' := by intros; rfl })
      ∃ A : Finset (I → I),
        (∀ f ∈ A, s+1 ≤ Module.finrank k (V ⧸ D f)) ∧
        (∀ x : V, ((Set.range x).ncard + s < Fintype.card I ↔ (∃ f ∈ A, x ∈ D f)))) := by
  classical
  intro k I _ _ s V D
  let A : Finset (I → I) :=
    Finset.univ.filter (fun f => (Set.range f).ncard + s < Fintype.card I)
  refine ⟨A, ?_, ?_⟩
  · intro f hf
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let e : (Set.range f → k) →ₗ[k] V :=
      { toFun := fun y i => y ⟨f i, ⟨i, rfl⟩⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he_inj : Function.Injective e := by
      intro y₁ y₂ h
      ext ⟨j, i, rfl⟩
      exact congr_fun h i
    have hrange : D f = LinearMap.range e := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨fun a => y a.1, rfl⟩
      · rintro ⟨y, rfl⟩
        refine ⟨fun j => if hj : j ∈ Set.range f then y ⟨j, hj⟩ else 0, ?_⟩
        ext i
        have hi : f i ∈ Set.range f := ⟨i, rfl⟩
        simp [e, hi]
    have hfin : Module.finrank k (D f) = (Set.range f).ncard := by
      rw [hrange, LinearMap.finrank_range_of_inj he_inj, Module.finrank_pi,
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hq := Submodule.finrank_quotient_add_finrank (D f)
    rw [hfin, Module.finrank_pi] at hq
    omega
  · intro x
    constructor
    · intro hx
      let rep : Set.range x → I := fun a => a.2.choose
      let f : I → I := fun i => rep ⟨x i, ⟨i, rfl⟩⟩
      refine ⟨f, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle : (Set.range f).ncard ≤ (Set.range x).ncard := calc
          (Set.range f).ncard ≤ (rep '' Set.univ).ncard :=
            Set.ncard_le_ncard (by
              rintro _ ⟨i, rfl⟩
              exact ⟨⟨x i, ⟨i, rfl⟩⟩, Set.mem_univ _, rfl⟩) (Set.toFinite _)
          _ ≤ (Set.univ : Set (Set.range x)).ncard := Set.ncard_image_le (Set.toFinite _)
          _ = (Set.range x).ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
        omega
      · refine ⟨x, ?_⟩
        ext i
        exact (⟨i, rfl⟩ : x i ∈ Set.range x).choose_spec
    · rintro ⟨f, hf, y, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hle : (Set.range (fun i => y (f i))).ncard ≤ (Set.range f).ncard := by
        rw [show (fun i => y (f i)) = y ∘ f from rfl, Set.range_comp]
        exact Set.ncard_image_le (Set.toFinite _)
      change (Set.range (fun i => y (f i))).ncard + s < Fintype.card I
      omega
