import Mathlib
open scoped Classical

/-- Period prefactor positivity bridge for the BSD entrances,
in the porting line from openai/math (Apache-2.0, main
0364b3e06d1c; the strong BSD statement there is over the
rationals, while the platform leading-coefficient entrance is
over a number field).  The entrance period factor begins with
`(|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ)`,
where `Δmin` is an ideal of the ring of integers.  For any
such ideal with finite quotient this lemma shows its absolute
norm is at least one and that the prefactor is a positive,
hence nonzero, real number, so entrance and U-line solutions
can use `Conjectures.Bsd.OmegaPrefactorPosApi` directly once
the minimal-discriminant ideal is supplied in this form.
Self-proved: an elliptic curve has unit discriminant, the
norm from a number field vanishes only at zero, and an ideal
with finite quotient has nonzero absolute norm.  The BSD
formula itself, the period integrals, the regulator value,
the Tamagawa product and the Tate-Shafarevich group are not
claimed. -/
theorem Conjectures.Bsd.OmegaPrefactorPosApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] (I : Ideal (NumberField.RingOfIntegers K)) [Finite (NumberField.RingOfIntegers K ⧸ I)], 1 ≤ I.absNorm ∧ 0 < (|(Algebra.norm ℚ W.Δ : ℝ)| / I.absNorm) ^ (1 / 12 : ℝ) ∧ (|(Algebra.norm ℚ W.Δ : ℝ)| / I.absNorm) ^ (1 / 12 : ℝ) ≠ 0 := by
  intro K _ _ _ W _ I _
  have hI : 1 ≤ I.absNorm :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff I).mpr inferInstance)
  have hΔ : W.Δ ≠ 0 := WeierstrassCurve.IsElliptic.isUnit.ne_zero
  have hnorm : Algebra.norm ℚ W.Δ ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hΔ
  have hbase : (0 : ℝ) < |(Algebra.norm ℚ W.Δ : ℝ)| / I.absNorm := by
    apply div_pos (abs_pos.mpr (by exact_mod_cast hnorm))
    exact_mod_cast hI
  have hpos : 0 < (|(Algebra.norm ℚ W.Δ : ℝ)| / I.absNorm) ^
      (1 / 12 : ℝ) :=
    Real.rpow_pos_of_pos hbase _
  exact ⟨hI, hpos, hpos.ne'⟩
