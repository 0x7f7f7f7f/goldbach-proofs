import Mathlib

theorem Conjectures.LanglandsBridges.DanusExpansionEdgeSection : (by
  classical
  exact
    ∀ (k V U W : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
      (P : V →ₗ[k] U) (F : V →ₗ[k] W),
      Function.Surjective P → (∀ w, ∃ x, P x = 0 ∧ F x = w) →
      ∃ s : (U × W) →ₗ[k] V,
        (∀ u w, P (s (u,w)) = u ∧ F (s (u,w)) = w) ∧
        IsCompl (LinearMap.range s) (LinearMap.ker P ⊓ LinearMap.ker F)) := by
  classical
  intro k V U W _ _ _ _ _ _ _ P F hp hf
  have hs : Function.Surjective (P.prod F) := by
    rintro ⟨u,w⟩
    obtain ⟨x,hx⟩ := hp u
    obtain ⟨y,hy,hz⟩ := hf (w - F x)
    refine ⟨x + y, Prod.ext ?_ ?_⟩
    · change P (x + y) = u
      rw [map_add, hx, hy, add_zero]
    · change F (x + y) = w
      rw [map_add, hz, add_sub_cancel]
  obtain ⟨s,hs'⟩ := (P.prod F).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have h (p : U × W) : (P.prod F) (s p) = p := LinearMap.congr_fun hs' p
  refine ⟨s, ?_, ?_⟩
  · intro u w
    exact ⟨congrArg Prod.fst (h (u,w)), congrArg Prod.snd (h (u,w))⟩
  · rw [← LinearMap.ker_prod]
    constructor
    · rw [disjoint_iff_inf_le]
      rintro _ ⟨⟨p,rfl⟩,hp'⟩
      have he : (P.prod F) (s p) = 0 := hp'
      rw [h] at he
      rw [he, map_zero]
      exact Submodule.zero_mem _
    · rw [codisjoint_iff_le_sup]
      intro x _
      refine Submodule.mem_sup.mpr ⟨s (P.prod F x), ⟨_,rfl⟩, x - s (P.prod F x),
        ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, h, sub_self]

