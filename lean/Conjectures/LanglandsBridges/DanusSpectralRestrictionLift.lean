import Mathlib

theorem Conjectures.LanglandsBridges.DanusSpectralRestrictionLift : (by
  classical
  exact
    ∀ (V W I D : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (R : V →ₗ[ℂ] W) (A : I → Submodule ℂ V) (B : D → Submodule ℂ W)
      (L : Submodule ℂ V) (b : I → D) (s : I) (T : I → Module.End ℂ V),
      iSupIndep B →
      (∀ i, ∀ v ∈ A i, R v ∈ B (b i)) →
      (∀ i, b i = b s → ∀ v ∈ A i ⊓ L, T i v ∈ A s ⊓ L ∧ R (T i v) = R v) →
      ∀ w ∈ B (b s), (∃ v ∈ ⨆ i, A i ⊓ L, R v = w) →
        ∃ v ∈ A s ⊓ L, R v = w) := by
  intro V W I D _ _ _ _ R A B L b s T hB hAB hT w hw ⟨v, hv, hvw⟩
  subst hvw
  let O : Submodule ℂ W := ⨆ (k : D) (_ : k ≠ b s), B k
  have hdis : Disjoint (B (b s)) O := hB (b s)
  have key : ∃ u ∈ A s ⊓ L, R v - R u ∈ O := by
    refine Submodule.iSup_induction _ (motive := fun v => ∃ u ∈ A s ⊓ L, R v - R u ∈ O) hv ?_ ?_ ?_
    · intro i x hx
      by_cases hi : b i = b s
      · exact ⟨T i x, (hT i hi x hx).1, by rw [(hT i hi x hx).2, sub_self]; exact O.zero_mem⟩
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero]
        exact (le_iSup₂ (f := fun k (_ : k ≠ b s) => B k) (b i) hi) (hAB i x hx.1)
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y ⟨u1, h1, k1⟩ ⟨u2, h2, k2⟩
      refine ⟨u1 + u2, add_mem h1 h2, ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact O.add_mem k1 k2
  obtain ⟨u, hu, hO⟩ := key
  refine ⟨u, hu, ?_⟩
  have := Submodule.disjoint_def.1 hdis _ (sub_mem hw (hAB s u hu.1)) hO
  exact (sub_eq_zero.1 this).symm
