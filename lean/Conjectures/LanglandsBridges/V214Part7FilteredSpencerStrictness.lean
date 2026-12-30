import Mathlib

theorem Conjectures.LanglandsBridges.V214Part7FilteredSpencerStrictness : (by
  classical
  exact
    ∀ (R A B C : Type) [CommRing R]
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (u : A →ₗ[R] B) (v : B →ₗ[R] C)
      (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (H : ℕ → Submodule R C),
      Monotone F → Monotone G → Monotone H → G 0 = ⊥ → (∀ b, ∃ i, b ∈ G i) →
      v.comp u = 0 → (∀ i, (F i).map u ≤ G i) → (∀ i, (G i).map v ≤ H i) →
      (∀ i b, b ∈ G (i+1) → v b ∈ H i → ∃ a ∈ F (i+1), b - u a ∈ G i) →
      LinearMap.ker v = LinearMap.range u ∧
      (∀ i, G i ⊓ LinearMap.range u = (F i).map u) ∧
      (∀ i, H i ⊓ LinearMap.range v = (G i).map v)) := by
  intro R A B C _ _ _ _ _ _ _ u v F G H hf hg hh hz hc he hu hv h
  have h0 (a) : v (u a) = 0 := DFunLike.congr_fun he a
  have aux (i) (b) (hb : b ∈ G i) (e : v b = 0) : b ∈ (F i).map u := by
    induction i generalizing b with
    | zero =>
      rw [hz,Submodule.mem_bot] at hb
      rw [hb];exact Submodule.zero_mem _
    | succ i ih =>
      obtain ⟨a,ha,hb'⟩ := h i b hb (by rw [e];simp)
      obtain ⟨x,hx,hex⟩ := ih _ hb' (by rw [map_sub,h0,e,sub_zero])
      exact ⟨x+a,(F _).add_mem (hf (Nat.le_succ _) hx) ha,by rw [map_add,hex,sub_add_cancel]⟩
  have hr : LinearMap.range u ≤ LinearMap.ker v := by rintro _ ⟨a,rfl⟩;exact h0 _
  refine ⟨le_antisymm ?_ hr,fun i => le_antisymm ?_ (le_inf (hu i) (LinearMap.map_le_range)),fun i => le_antisymm ?_ (le_inf (hv i) LinearMap.map_le_range)⟩
  · intro b hb
    obtain ⟨i,hi⟩ := hc b
    exact LinearMap.map_le_range (aux i b hi hb)
  · exact fun b hb => aux i b hb.1 (hr hb.2)
  · rintro y ⟨hy,b,rfl⟩
    obtain ⟨j,hj⟩ := hc b
    induction j generalizing b with
    | zero => exact ⟨b,hg (Nat.zero_le _) hj,rfl⟩
    | succ j ih =>
      by_cases hij : i ≤ j
      · obtain ⟨a,_,ha⟩ := h j b hj (hh hij hy)
        have e : v (b-u a) = v b := by rw [map_sub,h0,sub_zero]
        rw [← e]
        exact ih _ (by rw [e];exact hy) ha
      exact ⟨b,hg (by omega) hj,rfl⟩
