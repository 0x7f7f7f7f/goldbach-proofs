import Mathlib

/-- Discriminant norm bridge for the BSD entrances: the period
factor in the leading coefficient formula contains the absolute
value of the norm of the Weierstrass discriminant.  For an elliptic
curve the discriminant is nonzero, its norm down to the rationals
is nonzero, and hence that absolute value factor is nonzero.
Entrance and U-line solutions can use
`Conjectures.Bsd.DeltaNormNeZeroApi` for that step.  The BSD
formula itself is not claimed. -/
theorem Conjectures.Bsd.DeltaNormNeZeroApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic], W.Δ ≠ 0 ∧ Algebra.norm ℚ W.Δ ≠ 0 ∧ |(Algebra.norm ℚ W.Δ : ℝ)| ≠ 0 := by
  intro K _ _ _ W _
  have hΔ : W.Δ ≠ 0 := by
    first
      | exact W.Δ_ne_zero
      | exact (inferInstance : W.IsElliptic).isUnit_Δ.ne_zero
      | exact (WeierstrassCurve.isUnit_Δ W).ne_zero
      | exact (inferInstance : W.IsElliptic).Δ_isUnit.ne_zero
  have hnorm : Algebra.norm ℚ W.Δ ≠ 0 := by
    first
      | exact Algebra.norm_ne_zero_of_ne_zero hΔ
      | simpa [Algebra.norm_eq_zero_iff] using hΔ
      | exact fun h => hΔ (Algebra.norm_eq_zero_iff.mp h)
  refine ⟨hΔ, hnorm, ?_⟩
  apply abs_ne_zero.mpr
  exact_mod_cast hnorm
