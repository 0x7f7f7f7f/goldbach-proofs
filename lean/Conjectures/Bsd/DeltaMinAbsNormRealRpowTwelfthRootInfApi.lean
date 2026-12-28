import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTwelfthRootInfApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; ((Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) ∈ {y : ℝ | 0 ≤ y ∧ (Δmin.absNorm : ℝ) ≤ y ^ 12} ∧ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) = sInf {y : ℝ | 0 ≤ y ∧ (Δmin.absNorm : ℝ) ≤ y ^ 12})) := by
  intro K _ _ _ E _ _ D
  have aux (x : ℝ) (hx : 0 ≤ x) : IsLeast {y : ℝ | 0 ≤ y ∧ x ≤ y ^ 12} (x ^ (1 / 12 : ℝ)) := by
    have ht := Real.rpow_nonneg hx (1 / 12 : ℝ)
    have eq : (x ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    refine ⟨⟨ht,eq.ge⟩,?_⟩
    intro y hy
    exact (pow_le_pow_iff_left₀ ht hy.1 (by decide : (12 : ℕ) ≠ 0)).mp (eq.le.trans hy.2)
  have h := aux (D.absNorm : ℝ) (Nat.cast_nonneg _)
  exact ⟨h.1,h.csInf_eq.symm⟩
