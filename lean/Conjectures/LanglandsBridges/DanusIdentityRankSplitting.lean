import Mathlib

theorem Conjectures.LanglandsBridges.DanusIdentityRankSplitting : (by
  classical
  exact
    ∀ (k A B K X Y : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [AddCommGroup K] [Module k K]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      [FiniteDimensional k A] [FiniteDimensional k B]
      (u : X →ₗ[k] A) (g : A →ₗ[k] K) (r : K →ₗ[k] B) (v : B →ₗ[k] Y),
      Module.finrank k A = Module.finrank k B →
      Module.finrank k (LinearMap.range (v.comp (r.comp (g.comp u)))) = Module.finrank k A →
      Function.Bijective (r.comp g) ∧ IsCompl (LinearMap.range g) (LinearMap.ker r) ∧
      ∃ p : Module.End k K, p * p = p ∧ LinearMap.range p = LinearMap.range g ∧
        LinearMap.ker p = LinearMap.ker r) := by
  classical
  intro k A B K X Y _ _ _ _ _ _ _ _ _ _ _ _ _ u g r v he hh
  let f := r.comp g
  have hs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [← he,← hh,LinearMap.range_comp]
    refine le_trans (Submodule.finrank_map_le _ _) ?_
    apply Submodule.finrank_mono
    rintro y ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  have hi : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  have hc : IsCompl (LinearMap.range g) (LinearMap.ker r) := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro y ⟨x,rfl⟩ hy
      have h : f x = 0 := hy
      rw [hi (h.trans (map_zero f).symm),map_zero]
    · rw [codisjoint_iff]
      apply top_unique
      intro y _
      obtain ⟨a,ha⟩ := hs (r y)
      exact Submodule.mem_sup.mpr ⟨g a,⟨a,rfl⟩,y - g a,LinearMap.mem_ker.mpr (by
        rw [map_sub,show r (g a) = r y from ha,sub_self]),add_sub_cancel _ _⟩
  let P := (LinearMap.range g).projection (LinearMap.ker r) hc
  refine ⟨⟨hi,hs⟩,hc,P,?_,Submodule.range_projection hc,Submodule.ker_projection hc⟩
  ext x
  have hm : P x ∈ LinearMap.range g := by
    rw [← Submodule.range_projection hc]
    exact ⟨x,rfl⟩
  exact Submodule.projection_apply_left hc ⟨P x,hm⟩
