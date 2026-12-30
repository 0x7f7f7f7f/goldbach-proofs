import Mathlib

theorem Conjectures.LanglandsBridges.V2SatakeLiftIndependence : (by
  classical
  exact
    ∀ (G H W : Type) [Group G] [Group H] [Group W]
      (α : W →* MulAut G) (β : W →* MulAut H)
      (r : SemidirectProduct G W α →* SemidirectProduct H W β)
      (I : Subgroup W),
      (∀ x, (r x).right = x.right) →
      I ≤ α.ker → I ≤ β.ker →
      (∀ i ∈ I, (r ⟨1,i⟩).left = 1) →
      let T := fun {K : Type} [Group K] (θ : MulAut K) (x y : K) =>
        ∃ g : K, y = g * x * (θ g)⁻¹
      ∀ w v : W, w⁻¹ * v ∈ I →
        α v = α w ∧ β v = β w ∧
        (∀ x : G, (r ⟨x,v⟩).left = (r ⟨x,w⟩).left) ∧
        ∀ x y : G, T (α w) x y →
          T (β w) (r ⟨x,w⟩).left (r ⟨y,v⟩).left) := by
  classical
  intro G H W _ _ _ α β r I hr ha hb hi T w v hv
  have ea : α v = α w := by
    have h : α (w⁻¹*v) = 1 := ha hv
    rw [map_mul,map_inv,inv_mul_eq_one] at h
    exact h.symm
  have eb : β v = β w := by
    have h : β (w⁻¹*v) = 1 := hb hv
    rw [map_mul,map_inv,inv_mul_eq_one] at h
    exact h.symm
  have e (x : G) : (r ⟨x,v⟩).left = (r ⟨x,w⟩).left := by
    have h : (⟨x,v⟩ : SemidirectProduct G W α) = ⟨x,w⟩ * ⟨1,w⁻¹*v⟩ := by ext <;> simp
    rw [h,map_mul,SemidirectProduct.mul_left,hi _ hv,map_one,mul_one]
  refine ⟨ea,eb,e,?_⟩
  rintro x y ⟨g,rfl⟩
  rw [e]
  refine ⟨(r ⟨g,1⟩).left,?_⟩
  have h : (⟨g*x*(α w g)⁻¹,w⟩ : SemidirectProduct G W α) =
      ⟨g,1⟩ * ⟨x,w⟩ * (⟨g,1⟩ : SemidirectProduct G W α)⁻¹ := by ext <;> simp
  rw [h,map_mul,map_mul,map_inv]
  simp [hr]
