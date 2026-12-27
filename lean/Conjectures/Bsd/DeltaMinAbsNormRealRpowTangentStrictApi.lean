import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealRpowTangentStrictApi : (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (((Δmin.absNorm : ℝ) = 1 ∧ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) = 1 ∧ 1 + ((Δmin.absNorm : ℝ) - 1) / 12 = 1) ∨ ((1 : ℝ) < (Δmin.absNorm : ℝ) ∧ (Δmin.absNorm : ℝ) ^ (1 / 12 : ℝ) < 1 + ((Δmin.absNorm : ℝ) - 1) / 12 ∧ 1 + ((Δmin.absNorm : ℝ) - 1) / 12 < (Δmin.absNorm : ℝ)))) := by
  -- Nonzero product argument from DeltaMinNonzeroApi.
  intro K _ _ _ W _ _ Δmin
  have hne : (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ≠ ⊥ := by
    by_cases h : (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).Finite
    · rw [finprod_eq_prod _ h]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hpos : 0 < (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
  have hu : 1 ≤ (Δmin.absNorm : ℝ) := by exact_mod_cast (show 1 ≤ Δmin.absNorm from hpos)
  have hp := zero_lt_one.trans_le hu
  rcases hu.eq_or_lt with h|h
  · left
    simp [← h]
  right
  refine ⟨h, ?_, by linarith⟩
  let t := (Δmin.absNorm : ℝ) ^ (1/12 : ℝ)
  have ht : 1 < t := Real.one_lt_rpow h (by norm_num)
  have eq : t ^ 12 = (Δmin.absNorm : ℝ) := by
    unfold t
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have aux (x : ℝ) (hx : 1 < x) : x < 1 + (x^12 - 1)/12 := by
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : 0 < x-1 := by linarith
    have he : 0 < (x-1)^2 * (x^10+2*x^9+3*x^8+4*x^7+5*x^6+6*x^5+7*x^4+8*x^3+9*x^2+10*x+11) := by positivity
    linarith only [he]
  have e := aux t ht
  rw [eq] at e
  exact e
