import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem Conjectures.LanglandsBridges.DanusConicLieImage : (by
  classical
  exact
    ∀ (k I V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] (L : I → Module.End k V)
      (f : V →ₗ[k] W) (T : V ≃ₗ[k] V) (S : W ≃ₗ[k] W) (σ : Equiv.Perm I),
      let U := ⨆ i, LinearMap.range (L i)
      let K := ⨅ i, LinearMap.ker (L i)
      IsCompl U K → (∀ i, f.comp (L i) = 0) → (∀ x ∈ K, f x = 0 → x = 0) →
      (∀ i x, T (L i x) = L (σ i) (T x)) → (∀ x, S (f x) = f (T x)) →
      LinearMap.ker f = U ∧ ∃ e : K ≃ₗ[k] LinearMap.range f,
        (∀ x, (e x).val = f x.val) ∧
        ∀ x : K, ∃ y : K, y.val = T x.val ∧ (e y).val = S (e x).val) := by
  classical
  intro k I V W _ _ _ _ _ _ L f T S σ U K split vanish faithful act equiv
  have le : U ≤ LinearMap.ker f := iSup_le fun i => LinearMap.range_le_ker_iff.mpr (vanish i)
  have dec (x : V) : ∃ u ∈ U, ∃ y ∈ K, u + y = x := by
    apply Submodule.mem_sup.mp
    rw [split.sup_eq_top]
    exact Submodule.mem_top
  constructor
  · refine le_antisymm ?_ le
    intro x hx
    obtain ⟨u,hu,y,hy,rfl⟩ := dec x
    have h := LinearMap.mem_ker.mp hx
    rw [map_add,LinearMap.mem_ker.mp (le hu),zero_add] at h
    rwa [faithful y hy h,add_zero]
  let g : K →ₗ[k] LinearMap.range f := f.rangeRestrict.comp K.subtype
  have inj : Function.Injective g := by
    intro x y h
    have eq : f x.val = f y.val := congrArg Subtype.val h
    exact Subtype.ext (sub_eq_zero.mp (faithful _ (K.sub_mem x.property y.property)
      (by rw [map_sub,eq,sub_self])))
  have sur : Function.Surjective g := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨u,hu,y,hy,rfl⟩ := dec x
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    change f y = f (u + y)
    rw [map_add,LinearMap.mem_ker.mp (le hu),zero_add]
  refine ⟨LinearEquiv.ofBijective g ⟨inj,sur⟩,fun _ => rfl,?_⟩
  intro x
  have mem : T x.val ∈ K := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    have h : L j x.val = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp x.property j)
    rw [LinearMap.mem_ker,← act,h,map_zero]
  exact ⟨⟨T x.val,mem⟩,rfl,(equiv x.val).symm⟩
