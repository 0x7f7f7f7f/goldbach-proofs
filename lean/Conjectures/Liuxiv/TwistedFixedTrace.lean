import Mathlib

theorem Conjectures.Liuxiv.TwistedFixedTrace : (∀ (K J V : Type) [Field K] [CharZero K] [Group J] [Fintype J]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ρ : Representation K J V) (σ : MulAut J) (u : Module.End K V),
  (∀ g v, u (ρ g v) = ρ (σ g) (u v)) →
  ∃ t : Module.End K ρ.invariants,
    (∀ x : ρ.invariants, (t x).val = u x.val) ∧
    LinearMap.trace K ρ.invariants t =
      (Fintype.card J : K)⁻¹ * ∑ g : J, LinearMap.trace K V (u.comp (ρ g))) := by
  classical
  intro K J V _ _ _ _ _ _ _ ρ σ u hu
  let _ : Invertible (Fintype.card J : K) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  let f := u.comp ρ.invariants.subtype
  let g := ρ.averageMap.codRestrict ρ.invariants ρ.averageMap_invariant
  refine ⟨g.comp f, ?_, ?_⟩
  · intro x
    apply ρ.averageMap_id
    rw [ρ.mem_invariants]
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact (hu i x.val).symm.trans (congrArg u ((ρ.mem_invariants _).mp x.property i))
  · rw [LinearMap.trace_comp_comm']
    have h : f.comp g = (Fintype.card J : K)⁻¹ • ∑ i : J, u.comp (ρ i) := by
      ext x
      simp [f, g, GroupAlgebra.average, MonoidAlgebra.of_apply,
        LinearMap.sum_apply, map_sum, invOf_eq_inv]
    rw [h, map_smul, map_sum, smul_eq_mul]
