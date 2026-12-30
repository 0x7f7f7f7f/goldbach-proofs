import Mathlib

theorem Conjectures.LanglandsBridges.DanusPairDualScalarRetract : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V]
      [Module k V] [FiniteDimensional k V] [Nontrivial V] (ρ : G →* (V ≃ₗ[k] V)),
      let C := fun (g : G) (A : Module.End k V) =>
        (ρ g).toLinearMap.comp (A.comp (ρ g).symm.toLinearMap)
      ∃ P : Module.End k (Module.End k V),
        P * P = P ∧ LinearMap.range P = Submodule.span k ({1} : Set (Module.End k V)) ∧
        LinearMap.ker P = LinearMap.ker (LinearMap.trace k V) ∧
        (∀ g A, P (C g A) = C g (P A)) ∧
        (∀ A, P A = ((Module.finrank k V : k)⁻¹ * LinearMap.trace k V A) • 1)) := by
  classical
  intro k G V _ _ _ _ _ _ _ ρ C
  have hd : (Module.finrank k V : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := k) (M := V)).ne'
  let P : Module.End k (Module.End k V) :=
    ((Module.finrank k V : k)⁻¹ • LinearMap.trace k V).smulRight (1 : Module.End k V)
  have hp (A : Module.End k V) :
      P A = ((Module.finrank k V : k)⁻¹ * LinearMap.trace k V A) • 1 := rfl
  have ho : P 1 = 1 := by
    rw [hp, LinearMap.trace_one, inv_mul_cancel₀ hd, one_smul]
  refine ⟨P, ?_, ?_, ?_, ?_, hp⟩
  · apply LinearMap.ext
    intro A
    change P (P A) = P A
    rw [hp A, map_smul, ho]
  · apply le_antisymm
    · rintro _ ⟨A, rfl⟩
      rw [hp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1, ho⟩
  · ext A
    simp [LinearMap.mem_ker, hp, smul_eq_zero, hd]
  · intro g A
    have ht : LinearMap.trace k V (C g A) = LinearMap.trace k V A := by
      simpa only [C, LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' A (ρ g)
    rw [hp, ht, hp]
    apply LinearMap.ext
    intro x
    simp [C]
