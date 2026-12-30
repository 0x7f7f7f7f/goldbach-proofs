import Mathlib

theorem Conjectures.LanglandsBridges.CuspidalUnramifiedTwistRealization : (by
  classical
  exact
    ∀ (G Λ J I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CommGroup Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [IsMulTorsionFree Λ]
      (Γ : Subgroup G) (d : G →* Λ) (b : Λ →* ℂˣ)
      (V : Submodule ℂ (G → ℂ)) (K : Subgroup G)
      (Y : J → Type) [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, MeasureTheory.Measure (Y i))
      (u : ∀ i, Y i → G) (n : I → ℕ) (a : ∀ i, Fin (n i) → G)
      (m : I → Λ) (s : I → ℂ),
      let tr := fun g (f : G → ℂ) x => f (x * g)
      let cusp := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        ∀ i x, MeasureTheory.Integrable (fun y => f (u i y*x)) (μ i) ∧
          (∫ y, f (u i y*x) ∂(μ i)) = 0
      Continuous d → Γ ≤ d.ker → IsCompact (K : Set G) →
      (∀ i y, d (u i y) = 1) → (∀ i j, d (a i j) = m i) →
      (∀ f ∈ V, cusp f ∧ ∀ g, tr g f ∈ V) →
      (∀ f ∈ V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => tr g f)) = V) →
      ∀ f ∈ V, f ≠ 0 → (∀ k ∈ K, tr k f = f) →
      (∀ i, ∑ j, tr (a i j) f = s i • f) →
      ∃ W : Submodule ℂ (G → ℂ), ∃ e : V ≃ₗ[ℂ] W,
        (∀ x g, (e x).val g = (b (d g) : ℂ) * x.val g) ∧
        (∀ y ∈ W, cusp y ∧ ∀ g, tr g y ∈ W) ∧
        (∀ y ∈ W, y ≠ 0 → Submodule.span ℂ (Set.range (fun g => tr g y)) = W) ∧
        ∃ h ∈ W, h ≠ 0 ∧ (∀ k ∈ K, tr k h = h) ∧
          ∀ i, ∑ j, tr (a i j) h = ((b (m i) : ℂ) * s i) • h) := by
  classical
  intro G Λ J I _ _ _ _ _ _ _ Γ d b V K Y _ μ u n a m s tr cusp hd hΓ hK hu ha hv hir f hf hne hfix hev
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun z x => (b (d x)).val * z x
      map_add' := by intro z w;funext x;exact mul_add _ _ _
      map_smul' := by intro c z;funext x;exact mul_left_comm _ c _ }
  have ti : Function.Injective T := by
    intro x y h
    exact funext fun g => mul_left_cancel₀ (b (d g)).ne_zero (congrFun h g)
  let W := V.map T
  have et (g : G) (x : G → ℂ) : tr g (T x) = (b (d g)).val • T (tr g x) := by
    funext y
    change (b (d (y*g))).val * x (y*g) = (b (d g)).val * ((b (d y)).val * x (y*g))
    rw [map_mul,map_mul,Units.val_mul];ring
  have inv (x : G → ℂ) (hx : x ∈ V) (g : G) : tr g (T x) ∈ W := by
    rw [et]
    exact W.smul_mem _ ⟨_,(hv x hx).2 g,rfl⟩
  have nz : T f ≠ 0 := fun h => hne (ti (h.trans (map_zero T).symm))
  refine ⟨W,Submodule.equivMapOfInjective T ti V,fun _ _ => rfl,?_,?_,T f,
    ⟨f,hf,rfl⟩,nz,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨?_,?_⟩,inv x hx⟩
    · intro γ hγ g
      have e : d γ = 1 := hΓ hγ
      change (b (d (γ*g))).val * x (γ*g) = _
      rw [map_mul,e,one_mul,(hv x hx).1.1 γ hγ];rfl
    intro i g
    have e : (fun y => T x (u i y*g)) = (fun y => (b (d g)).val * x (u i y*g)) := by
      funext y
      change (b (d (u i y*g))).val * _ = _
      rw [map_mul,hu,one_mul]
    rw [e]
    obtain ⟨h1,h2⟩ := (hv x hx).1.2 i g
    exact ⟨h1.const_mul _,by rw [MeasureTheory.integral_const_mul,h2,mul_zero]⟩
  · rintro _ ⟨x,hx,rfl⟩ hn
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨g,rfl⟩;exact inv x hx g
    have hg := hir x hx (by intro h;rw [h,map_zero] at hn;contradiction)
    unfold W
    rw [← hg,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    apply (Submodule.smul_mem_iff _ (b (d g)).ne_zero).mp
    rw [← et]
    exact Submodule.subset_span ⟨g,rfl⟩
  · intro k hk
    have ht : ((K.map d) : Set Λ).Finite := (hK.image hd).finite_of_discrete
    letI : Finite (K.map d) := ht
    let z : K.map d := ⟨d k,⟨k,hk,rfl⟩⟩
    have he : d k = 1 := by
      by_contra h
      have ep : z.val ^ orderOf z = 1 := congrArg Subtype.val (pow_orderOf_eq_one z)
      exact (orderOf_pos z).ne' (IsMulTorsionFree.pow_right_injective h
        (show d k ^ orderOf z = d k ^ 0 from ep.trans (pow_zero _).symm))
    rw [et,he,map_one,Units.val_one,one_smul,hfix k hk]
  · intro i
    simp_rw [et,ha]
    rw [← Finset.smul_sum,← map_sum,hev,map_smul,mul_smul]
