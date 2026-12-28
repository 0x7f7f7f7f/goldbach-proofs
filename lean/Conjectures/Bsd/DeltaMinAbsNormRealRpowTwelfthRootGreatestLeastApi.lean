import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTwelfthRootGreatestLeastApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (IsGreatest {y : ℝ | 0 ≤ y ∧ y ^ 12 ≤ (Δmin.absNorm : ℝ)} ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)) ∧ IsLeast {y : ℝ | 0 ≤ y ∧ (Δmin.absNorm : ℝ) ≤ y ^ 12} ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ)))) := by
  intro K _ _ _ E _ _ Δmin
  let x : ℝ := Δmin.absNorm
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hr : 0 ≤ x ^ (1 / 12 : ℝ) := Real.rpow_nonneg hx _
  have he : (x ^ (1 / 12 : ℝ)) ^ 12 = x := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (12 : ℕ) ≠ 0 by decide)
  refine ⟨⟨⟨hr, he.le⟩, ?_⟩, ⟨⟨hr, he.ge⟩, ?_⟩⟩
  · rintro y ⟨hy, h⟩
    exact (pow_le_pow_iff_left₀ hy hr (show (12 : ℕ) ≠ 0 by decide)).mp (h.trans he.ge)
  · rintro y ⟨hy, h⟩
    exact (pow_le_pow_iff_left₀ hr hy (show (12 : ℕ) ≠ 0 by decide)).mp (he.le.trans h)
