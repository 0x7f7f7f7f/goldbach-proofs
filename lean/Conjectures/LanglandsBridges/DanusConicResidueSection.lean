import Mathlib
-- Source: Danus, Langlands_function_fields_fact_graph, facts/f93ff36d29d4318f.md, L60.
-- Splitting the residue on the conic, related manuscript https://jihaoliu.org/abs/2612.0205v1/.

theorem Conjectures.LanglandsBridges.DanusConicResidueSection : (by
  classical
  exact
    ∀ (k C V W : Type) [Field k] [AddCommGroup C] [Module k C]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (f : C →ₗ[k] (V × W)) (i : V →ₗ[k] C),
      (∀ v, f (i v) = (v,0)) → Function.Surjective (LinearMap.snd k V W |>.comp f) →
      ∃ s : (V × W) →ₗ[k] C, (∀ p, f (s p) = p) ∧
        (∀ v, s (v,0) = i v) ∧ IsCompl (LinearMap.range s) (LinearMap.ker f)) := by
  intro k C V W _ _ _ _ _ _ _ f i hi hs
  obtain ⟨g,hg⟩ := ((LinearMap.snd k V W).comp f).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have h (w : W) : (f (g w)).2 = w := DFunLike.congr_fun hg w
  let j : W →ₗ[k] C := g - i.comp ((LinearMap.fst k V W).comp (f.comp g))
  let s : V × W →ₗ[k] C := i.coprod j
  have hsec (p : V × W) : f (s p) = p := by
    change f (i p.1 + (g p.2 - i (f (g p.2)).1)) = p
    rw [map_add, map_sub, hi, hi]
    exact Prod.ext (by simp) (by simp [h])
  refine ⟨s, hsec, ?_, ?_⟩
  · intro v
    change i v + j 0 = i v
    rw [map_zero, add_zero]
  · constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨p,rfl⟩ hz
      rw [LinearMap.mem_ker,hsec] at hz
      rw [hz,map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro c _
      exact Submodule.mem_sup.mpr ⟨s (f c), ⟨f c,rfl⟩, c - s (f c),
        LinearMap.mem_ker.mpr (by rw [map_sub,hsec,sub_self]), by abel⟩
