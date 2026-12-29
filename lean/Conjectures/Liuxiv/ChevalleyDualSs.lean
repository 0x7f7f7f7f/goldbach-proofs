import Mathlib

theorem Conjectures.Liuxiv.ChevalleyDualSs : (∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V),
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule →
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.dual.asModule) := by
  classical
  intro Γ V _ _ _ _ ρ h
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at h ⊢
  constructor
  intro U
  let A : Subrepresentation ρ :=
    { toSubmodule := U.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule := by
        intro g v hv
        rw [Submodule.mem_dualCoannihilator] at hv ⊢
        intro φ hφ
        have t := hv _ (U.apply_mem_toSubmodule g⁻¹ hφ)
        rw [Representation.dual_apply, inv_inv] at t
        exact t }
  obtain ⟨B,hB⟩ := exists_isCompl A
  let C : Subrepresentation ρ.dual :=
    { toSubmodule := B.toSubmodule.dualAnnihilator
      apply_mem_toSubmodule := by
        intro g φ hφ
        rw [Submodule.mem_dualAnnihilator] at hφ ⊢
        intro v hv
        exact hφ _ (B.apply_mem_toSubmodule g⁻¹ hv) }
  have hAB : IsCompl A.toSubmodule B.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hB ⊢
    exact ⟨congrArg Subrepresentation.toSubmodule hB.1,congrArg Subrepresentation.toSubmodule hB.2⟩
  have hd := Subspace.isCompl_dualAnnihilator hAB
  change IsCompl U.toSubmodule.dualCoannihilator.dualAnnihilator C.toSubmodule at hd
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hd
  refine ⟨C,?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hd ⊢
  exact ⟨Subrepresentation.toSubmodule_injective hd.1,Subrepresentation.toSubmodule_injective hd.2⟩
