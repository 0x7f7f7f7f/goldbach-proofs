import Mathlib

theorem Conjectures.LanglandsBridges.GenusOneComponentReturnSelection : (by
  classical
  exact
    ∀ (k J D M V I G P W L : Type*) [Field k] [Group J] [TopologicalSpace J]
      [Group D] [Finite D] [AddCommGroup M] [Module k M]
      [AddCommGroup V] [Module k V] [Group G]
      [Group P] [TopologicalSpace P] [Group W] [Group L] [TopologicalSpace L] [T2Space L]
      (q : J →* D) (α : J ≃* J) (β : D ≃* D)
      (ι : M →ₗ[k] V) (ρ : G →* Module.End k V)
      (proj : Set J → Module.End k M) (cusp : Submodule k M)
      (T : I → Module.End k M) (val : I → k)
      (j : W →* P) (σ : W →* L),
      let orbit := Set.range (fun g => g * (α g)⁻¹)
      let cyc := fun x : V => Submodule.span k (Set.range fun g => ρ g x)
      let C := LinearMap.range (proj orbit)
      Function.Surjective q → (∀ g, q (α g) = β (q g)) →
      (∀ d, IsPreconnected (q ⁻¹' ({d} : Set D))) →
      IsOpen orbit → IsClosed orbit →
      (∀ d, (β d = d → d = 1)) →
      proj Set.univ ≠ 0 → Function.Injective ι →
      (∀ x, (x ∈ C → x ∈ cusp ∧ (∀ i, T i x = val i • x) ∧
        ∀ z, (z ∈ cyc (ι x) → z ≠ 0 → ι x ∈ cyc z))) →
      DenseRange j → (∃ a : P →* L, Continuous a ∧ a.comp j = σ) →
      Function.Bijective (fun d => d * (β d)⁻¹) ∧ orbit = Set.univ ∧
      proj orbit = proj Set.univ ∧
      (∃! a : P →* L, Continuous a ∧ a.comp j = σ) ∧
      ∃ x : M, x ≠ 0 ∧ x ∈ C ∧ x ∈ cusp ∧ (∀ i, T i x = val i • x) ∧
        cyc (ι x) ≠ ⊥ ∧
        (∀ g z, (z ∈ cyc (ι x) → ρ g z ∈ cyc (ι x))) ∧
        (∀ U : Submodule k V, (U ≤ cyc (ι x) →
          (∀ g z, (z ∈ U → ρ g z ∈ U)) → U = ⊥ ∨ U = cyc (ι x)))) := by
  classical
  intro k J D M V I G P W L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q α β ι ρ proj cusp T val j σ orbit cyc C sur qa pc op cl fix nonzero inj pick dense ext
  have one : Function.Injective (fun d => d * (β d)⁻¹) := by
    intro a b h
    have e : β (b⁻¹*a) = b⁻¹*a := by
      rw [map_mul,map_inv]
      have z := congrArg (fun x => b⁻¹*x*β a) h
      simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at z
      exact z.symm
    exact (inv_mul_eq_one.mp (fix _ e)).symm
  have onto := Finite.surjective_of_injective one
  have all : orbit = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨d,hd⟩ := onto (q x)
    obtain ⟨g,rfl⟩ := sur d
    have h : g * (α g)⁻¹ ∈ q ⁻¹' ({q x} : Set D) := by
      change q (g * (α g)⁻¹) = q x
      rw [map_mul,map_inv,qa]
      exact hd
    exact (pc (q x)).subset_isClopen (t:=orbit) ⟨cl,op⟩
      ⟨_,h,g,rfl⟩ (by exact Set.mem_singleton _ : x ∈ q ⁻¹' ({q x} : Set D))
  refine ⟨⟨one,onto⟩,all,congrArg proj all,?_,?_⟩
  · obtain ⟨a,ha,hj⟩ := ext
    refine ⟨a,⟨ha,hj⟩,?_⟩
    rintro b ⟨hb,hb'⟩
    exact DFunLike.ext' (dense.equalizer hb ha (congrArg DFunLike.coe (hb'.trans hj.symm)))
  have someX : ∃ x ∈ C, x ≠ 0 := by
    by_contra! h
    apply nonzero
    rw [←all]
    apply LinearMap.ext
    intro y
    exact h _ ⟨y,rfl⟩
  obtain ⟨x,hx,h0⟩ := someX
  obtain ⟨hc,hT,gen⟩ := pick x hx
  have mx : ι x ∈ cyc (ι x) := Submodule.subset_span ⟨1,by simp⟩
  have sub {z : V} {U : Submodule k V} (hz : z ∈ U)
      (st : ∀ g v, v ∈ U → ρ g v ∈ U) : cyc z ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact st g z hz
  refine ⟨x,h0,hx,hc,hT,?_,?_,?_⟩
  · intro he
    rw [he,Submodule.mem_bot] at mx
    exact h0 (inj (mx.trans (map_zero ι).symm))
  · intro g z hz
    have inc : cyc (ι x) ≤ (cyc (ι x)).comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨g*a,by dsimp only;rw [map_mul];rfl⟩
    exact inc hz
  · intro U leu st
    by_cases h : U = ⊥
    · exact Or.inl h
    obtain ⟨z,hu,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact Or.inr (le_antisymm leu (sub ((sub hu st) (gen z (leu hu) hz)) st))
