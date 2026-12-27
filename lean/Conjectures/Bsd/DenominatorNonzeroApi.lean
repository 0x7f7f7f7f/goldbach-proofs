import Mathlib

theorem Conjectures.Bsd.DenominatorNonzeroApi : (∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] [Module.Finite ℤ W.Point], 0 < Real.sqrt |(NumberField.discr K : ℝ)| ∧ 0 < Real.sqrt |(NumberField.discr K : ℝ)| * ((Nat.card (AddCommGroup.torsion W.Point) : ℝ) ^ 2) ∧ Real.sqrt |(NumberField.discr K : ℝ)| * ((Nat.card (AddCommGroup.torsion W.Point) : ℝ) ^ 2) ≠ 0) := by
  intro K _ _ _ W _ _
  rw [← Submodule.torsion_int]
  letI : Finite (Submodule.torsion ℤ W.Point) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have p : 0 < Nat.card (Submodule.torsion ℤ W.Point) := Nat.card_pos
  have a := Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K : (NumberField.discr K : ℝ) ≠ 0))
  have b := mul_pos a (pow_pos (show 0 < (Nat.card (Submodule.torsion ℤ W.Point) : ℝ) by exact_mod_cast p) 2)
  exact ⟨a,b,b.ne'⟩
