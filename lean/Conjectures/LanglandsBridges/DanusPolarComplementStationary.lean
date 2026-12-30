import Mathlib

theorem Conjectures.LanglandsBridges.DanusPolarComplementStationary : (by
  classical
  exact
    ∀ (R U V : Type) [CommRing R] [AddCommGroup U] [Module R U]
      [AddCommGroup V] [Module R V] (Q : QuadraticForm R (U × V))
      (A : V ≃ₗ[R] Module.Dual R V) (B : U →ₗ[R] Module.Dual R V),
      (∀ u v w, Q ((u,v) + (0,w)) - Q (u,v) - Q (0,w) = A v w + B u w) →
      ∃! L : U →ₗ[R] V, (∀ u w, Q (u,L u + w) = Q (u,L u) + Q (0,w)) ∧
        ∀ u v, (∀ w, Q (u,v + w) = Q (u,v) + Q (0,w)) → v = L u) := by
  intro R U V _ _ _ _ _ Q A B h
  have h' : ∀ u v w, Q (u, v + w) = Q (u,v) + Q (0,w) + (A v w + B u w) := by
    intro u v w
    have h1 := h u v w
    rw [Prod.mk_add_mk, add_zero] at h1
    linear_combination h1
  have hst : ∀ u v, (∀ w, Q (u,v + w) = Q (u,v) + Q (0,w)) ↔ A v = - B u := by
    intro u v
    constructor
    · intro h1
      apply LinearMap.ext
      intro w
      have h2 := h1 w
      rw [h'] at h2
      change A v w = - B u w
      linear_combination h2
    · intro h1 w
      rw [h', h1]
      simp
  refine ⟨-(A.symm.toLinearMap.comp B), ⟨?_, ?_⟩, ?_⟩
  · intro u
    refine (hst u _).mpr ?_
    simp
  · intro u v hv
    apply A.injective
    rw [(hst u v).mp hv]
    simp
  · rintro L ⟨h1, _⟩
    apply LinearMap.ext
    intro u
    apply A.injective
    rw [(hst u (L u)).mp (h1 u)]
    simp
