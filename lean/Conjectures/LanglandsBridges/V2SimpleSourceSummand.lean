import Mathlib

theorem Conjectures.LanglandsBridges.V2SimpleSourceSummand : (by
  classical
  exact
    ∀ (R I X : Type) [Ring R] [AddCommGroup X] [Module R X] [IsSimpleModule R X]
      (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
      (U : Submodule R (∀ i, V i)) (Q : U →ₗ[R] X) (S : Finset I),
      Function.Surjective Q → (∀ u : U, ∀ i ∉ S, u.val i = 0) →
      ∃ i ∈ S, ∃ D : Finset I, D ⊆ S ∧ i ∉ D ∧
        ∃ B : Submodule R (V i), ∃ p : B →ₗ[R] X, Function.Surjective p ∧
          (∀ u : U, (∀ j ∈ D, u.val j = 0) → ∃ h : u.val i ∈ B, p ⟨u.val i,h⟩ = Q u) ∧
          ∀ v : B, ∃ u : U, (∀ j ∈ D, u.val j = 0) ∧ u.val i = v.val) := by
  classical
  intro R I X _ _ _ _ V _ _ U Q S hQ hS
  let W : Finset I → Submodule R U := fun D => ⨅ j ∈ D, LinearMap.ker ((LinearMap.proj j : (∀ i, V i) →ₗ[R] V j).comp U.subtype)
  have hW : ∀ D u, u ∈ W D ↔ ∀ j ∈ D, u.val j = 0 := by
    intro D u
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have := IsSimpleModule.nontrivial R X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let F : Finset (Finset I) := S.powerset.filter fun D => ∃ u ∈ W D, Q u ≠ 0
  have hF : F.Nonempty := by
    obtain ⟨u, hu⟩ := hQ x
    exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, u,
      (hW _ _).mpr (fun j hj => absurd hj (Finset.notMem_empty j)), by rw [hu]; exact hx⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hDS, u0, hu0, hQ0⟩ := Finset.mem_filter.mp hD
  rw [Finset.mem_powerset] at hDS
  obtain ⟨i, hiS, hiD⟩ : ∃ i ∈ S, i ∉ D := by
    by_contra h
    push Not at h
    apply hQ0
    have : u0 = 0 := by
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ S
      · exact (hW _ _).mp hu0 j (h j hj)
      · exact hS u0 j hj
    rw [this, map_zero]
  have hker : ∀ u ∈ W D, u.val i = 0 → Q u = 0 := by
    intro u hu hi
    by_contra hne
    have h1 : insert i D ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiS hDS), u,
      (hW _ _).mpr (fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact (hW _ _).mp hu j hj), hne⟩
    have h2 := hmax _ h1
    rw [Finset.card_insert_of_notMem hiD] at h2
    omega
  let e : W D →ₗ[R] V i := ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).comp U.subtype).comp (W D).subtype
  have he : ∀ w, e w = w.val.val i := fun _ => rfl
  have wd : ∀ w w' : W D, e w = e w' → Q w.val = Q w'.val := by
    intro w w' h
    have h1 := hker (w - w').val (w - w').2 (by
      have : e (w - w') = 0 := (LinearMap.map_sub e w w').trans (by rw [h, sub_self])
      exact this)
    have h2 : Q (w - w').val = Q w.val - Q w'.val := map_sub Q _ _
    rw [h2] at h1
    exact sub_eq_zero.mp h1
  have hex : ∀ v : LinearMap.range e, ∃ w, e w = v.val := fun v => v.2
  choose τ hτ using hex
  let p : LinearMap.range e →ₗ[R] X :=
    { toFun := fun v => Q (τ v).val
      map_add' := fun v v' => by
        rw [← map_add]
        exact wd _ (τ v + τ v') (by rw [map_add, hτ, hτ, hτ]; rfl)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]
        exact wd _ (c • τ v) (by rw [map_smul, hτ, hτ]; rfl) }
  have hp : ∀ (w : W D) (v : LinearMap.range e), e w = v.val → p v = Q w.val := fun w v h => wd _ _ ((hτ v).trans h.symm)
  refine ⟨i, hiS, D, hDS, hiD, LinearMap.range e, p, ?_, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range p)).resolve_left fun h => hQ0 ?_
    have h1 : p ⟨e ⟨u0, hu0⟩, ⟨_, rfl⟩⟩ ∈ LinearMap.range p := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot, hp ⟨u0, hu0⟩ _ rfl] at h1
    exact h1
  · intro u hu
    exact ⟨⟨⟨u, (hW _ _).mpr hu⟩, rfl⟩, hp ⟨u, (hW _ _).mpr hu⟩ _ rfl⟩
  · rintro ⟨_, w, rfl⟩
    exact ⟨w.val, (hW _ _).mp w.2, rfl⟩
