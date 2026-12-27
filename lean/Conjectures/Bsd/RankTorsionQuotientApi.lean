import Mathlib

theorem Conjectures.Bsd.RankTorsionQuotientApi : (∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] [Module.Finite ℤ W.Point], Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point) ∧ Module.finrank ℤ W.Point = Module.finrank ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)) := by
  intro K _ _ _ W _ _
  exact ⟨inferInstance, (finrank_quotient_eq_of_le_torsion
    (show Submodule.torsion ℤ W.Point ≤ Submodule.torsion ℤ W.Point from le_rfl)).symm⟩
