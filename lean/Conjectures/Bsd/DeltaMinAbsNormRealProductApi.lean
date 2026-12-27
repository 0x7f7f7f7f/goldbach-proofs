import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormRealProductApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin.absNorm : ℝ) = finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => (v.asIdeal.absNorm : ℝ) ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K),
      (finprod f).absNorm = finprod fun v => (f v).absNorm := by
    intro f
    have hsupp : Function.mulSupport (fun v => (f v).absNorm) =
        Function.mulSupport f := by
      ext v
      simp [Function.mem_mulSupport, Ideal.absNorm_eq_one_iff, Ideal.one_eq_top]
    by_cases hf : Function.HasFiniteMulSupport f
    · exact map_finprod Ideal.absNorm hf
    · rw [finprod_of_not_hasFiniteMulSupport hf,
        finprod_of_not_hasFiniteMulSupport (by
          intro h
          apply hf
          unfold Function.HasFiniteMulSupport at h ⊢
          rw [← hsupp]
          exact h)]
      exact map_one Ideal.absNorm
  have key2 : ∀ f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ,
      ((finprod f : ℕ) : ℝ) = finprod fun v => (f v : ℝ) := by
    intro f
    have hsupp : Function.mulSupport (fun v => (f v : ℝ)) =
        Function.mulSupport f := by
      ext v
      simp [Function.mem_mulSupport]
    by_cases hf : Function.HasFiniteMulSupport f
    · have h := map_finprod (Nat.castRingHom ℝ) hf
      simpa using h
    · rw [finprod_of_not_hasFiniteMulSupport hf,
        finprod_of_not_hasFiniteMulSupport (by
          intro h
          apply hf
          unfold Function.HasFiniteMulSupport at h ⊢
          rw [← hsupp]
          exact h)]
      simp
  show ((finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm : ℝ) =
    finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => (v.asIdeal.absNorm : ℝ) ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
  rw [key, key2]
  congr 1
  funext v
  rw [map_pow Ideal.absNorm v.asIdeal (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat]
  push_cast
  ring
