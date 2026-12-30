import Mathlib

theorem Conjectures.LanglandsBridges.DanusKillingDerivationRecovery : (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (a : V →ₗ[k] Module.End k V),
    (∀ x y, a x * a y - a y * a x = a (a x y)) →
    (∀ x, (∀ y, LinearMap.trace k V (a x * a y) = 0) → x = 0) →
    ∀ D : Module.End k V, (∀ x, D * a x - a x * D = a (D x)) →
    ∃! y, D = a y) := by
  classical
  intro k V _ _ _ _ a ha hn D hd
  let pair : Module.End k V →ₗ[k] Module.Dual k V :=
    { toFun := fun E =>
        { toFun := fun y => LinearMap.trace k V (E * a y)
          map_add' := by intro x y; rw [map_add,mul_add,map_add]
          map_smul' := by intro c x; rw [map_smul,mul_smul_comm,map_smul]; rfl }
      map_add' := by
        intro E F
        ext y
        change LinearMap.trace k V ((E + F) * a y) = _
        rw [add_mul,map_add]
        rfl
      map_smul' := by
        intro c E
        ext y
        change LinearMap.trace k V ((c • E) * a y) = _
        rw [smul_mul_assoc,map_smul]
        rfl }
  have inj : Function.Injective (pair.comp a) := by
    intro x y e
    apply sub_eq_zero.mp
    apply hn
    intro z
    have h : pair.comp a (x-y) = 0 := by rw [map_sub,e,sub_self]
    exact LinearMap.congr_fun h z
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank k V = Module.finrank k (Module.Dual k V) from Subspace.dual_finrank_eq.symm)).mp inj
  obtain ⟨u,hu⟩ := onto (pair D)
  have same (x : V) : LinearMap.trace k V (a u * a x) = LinearMap.trace k V (D * a x) :=
    LinearMap.congr_fun hu x
  have cyc (E F G : Module.End k V) : LinearMap.trace k V ((E*F - F*E)*G) =
      LinearMap.trace k V (E * (F*G - G*F)) := by
    simpa only [Ring.lie_def] using LinearMap.trace_lie_mul_eq E F G
  refine ⟨u,?_,?_⟩
  · ext x
    apply sub_eq_zero.mp
    apply hn
    intro y
    rw [map_sub,sub_mul,map_sub,← hd,← ha u x,cyc,cyc,ha, same,sub_self]
  intro y hy
  apply inj
  change pair (a y) = pair (a u)
  rw [← hy]
  exact hu.symm
