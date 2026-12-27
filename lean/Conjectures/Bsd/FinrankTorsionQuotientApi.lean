import Mathlib

theorem Conjectures.Bsd.FinrankTorsionQuotientApi : (∀ (G : Type) [AddCommGroup G] [Module.Finite ℤ G], Module.finrank ℤ (G ⧸ Submodule.torsion ℤ G) = Module.finrank ℤ G ∧ Module.rank ℤ (G ⧸ Submodule.torsion ℤ G) = Module.rank ℤ G ∧ Nonempty (Module.Basis (Fin (Module.finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))) := by
  intro G _ _
  have h := finrank_quotient_eq_of_le_torsion
    (show Submodule.torsion ℤ G ≤ Submodule.torsion ℤ G from le_rfl)
  refine ⟨h, ?_, ?_⟩
  · rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, h]
  · rw [← h]
    exact ⟨Module.finBasis ℤ (G ⧸ Submodule.torsion ℤ G)⟩
