import Mathlib

theorem Conjectures.Bsd.DenominatorNeZeroApi : (∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] [Module.Finite ℤ W.Point], Real.sqrt |(NumberField.discr K : ℝ)| * (Nat.card (AddCommGroup.torsion W.Point) : ℝ) ^ 2 ≠ 0) := by
  intro K _ _ _ W _ _
  rw [← Submodule.torsion_int]
  letI : Finite (Submodule.torsion ℤ W.Point) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have p : 0 < Nat.card (Submodule.torsion ℤ W.Point) := Nat.card_pos
  exact mul_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K))).ne' (pow_ne_zero _ (by exact_mod_cast p.ne'))
