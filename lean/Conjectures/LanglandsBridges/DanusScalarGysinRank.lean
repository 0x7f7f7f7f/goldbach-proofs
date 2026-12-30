import Mathlib

theorem Conjectures.LanglandsBridges.DanusScalarGysinRank : (by
  classical
  exact
    ∀ (k V U W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
      (L : Module.End k V) (d : U →ₗ[k] V) (p : V →ₗ[k] W),
      LinearMap.range d = LinearMap.ker L → LinearMap.ker p = LinearMap.range L →
      Module.finrank k (LinearMap.range (p.comp d)) +
        2*Module.finrank k (LinearMap.range L) =
        Module.finrank k V + Module.finrank k (LinearMap.range (L*L))) := by
  intro k V U W _ _ _ _ _ _ _ _ L d p hd hp
  have hm : Module.finrank k ((LinearMap.ker L).map p) +
      Module.finrank k (LinearMap.ker L ⊓ LinearMap.range L : Submodule k V) =
      Module.finrank k (LinearMap.ker L) := by
    have h := p.rank_map_add_rank_inf_ker (LinearMap.ker L)
    rw [hp] at h
    simp only [← Module.finrank_eq_rank] at h
    exact_mod_cast h
  have hn : Module.finrank k ((LinearMap.range L).map L) +
      Module.finrank k (LinearMap.ker L ⊓ LinearMap.range L : Submodule k V) =
      Module.finrank k (LinearMap.range L) := by
    have h := L.rank_map_add_rank_inf_ker (LinearMap.range L)
    rw [inf_comm] at h
    simp only [← Submodule.finrank_eq_rank] at h
    exact_mod_cast h
  have := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, hd, show L * L = L.comp L by rfl, LinearMap.range_comp]
  omega
