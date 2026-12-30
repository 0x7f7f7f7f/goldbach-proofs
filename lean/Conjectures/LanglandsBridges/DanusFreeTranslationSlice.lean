import Mathlib

theorem Conjectures.LanglandsBridges.DanusFreeTranslationSlice : (by
  classical
  exact
    ∀ (k V W F : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [AddCommGroup F] [Module k F] [FiniteDimensional k F]
      (L : V →ₗ[k] W) (E : V →ₗ[k] F),
      (∀ x, L x = 0 → E x = 0 → x = 0) →
      ∃ (D : Submodule k F) (e : (LinearMap.range L × F) ≃ₗ[k] (V × D)),
        Module.finrank k D + Module.finrank k (LinearMap.ker L) = Module.finrank k F ∧
        (∀ (v : V) (d : D), e.symm (v,d) = (L.rangeRestrict v, E v + d.val))) := by
  classical
  intro k V W F _ _ _ _ _ _ _ _ _ L E h
  obtain ⟨D,hD⟩ := Submodule.exists_isCompl ((LinearMap.ker L).map E)
  let T : (V × D) →ₗ[k] (LinearMap.range L × F) :=
    (L.rangeRestrict.comp (LinearMap.fst k V D)).prod
      ((E.comp (LinearMap.fst k V D)) + D.subtype.comp (LinearMap.snd k V D))
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨x,d⟩ he
    change (L.rangeRestrict x,E x + d.val) = (0,0) at he
    obtain ⟨hx,hd⟩ := Prod.mk.inj he
    have hl : L x = 0 := congrArg Subtype.val hx
    have hE : E x = 0 := by
      apply (Submodule.disjoint_def.mp hD.disjoint) _ (show E x ∈ (LinearMap.ker L).map E from ⟨x,hl,rfl⟩)
      rw [eq_neg_of_add_eq_zero_left hd]
      exact D.neg_mem d.property
    exact Prod.ext (h x hl hE) (Subtype.ext (by simpa [hE] using hd))
  have sur : Function.Surjective T := by
    rintro ⟨⟨_,x,rfl⟩,y⟩
    obtain ⟨u,⟨z,hz,rfl⟩,d,hd,he⟩ :=
      Submodule.mem_sup.mp (show y - E x ∈ (LinearMap.ker L).map E ⊔ D by rw [hD.sup_eq_top]; trivial)
    refine ⟨(x+z,⟨d,hd⟩),Prod.ext (Subtype.ext ?_) ?_⟩
    · change L (x+z) = L x
      rw [map_add,LinearMap.mem_ker.mp hz,add_zero]
    · change E (x+z) + d = y
      rw [map_add,add_assoc,he,add_sub_cancel]
  let e := LinearEquiv.ofBijective T ⟨inj,sur⟩
  refine ⟨D,e.symm,?_,fun _ _ => rfl⟩
  have ht := e.finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod] at ht
  have := L.finrank_range_add_finrank_ker
  omega
