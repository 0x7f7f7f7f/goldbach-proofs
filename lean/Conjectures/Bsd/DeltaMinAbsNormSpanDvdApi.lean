import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormSpanDvdApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (((Δmin.absNorm : NumberField.RingOfIntegers K)) ∈ Δmin ∧ Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} ≤ Δmin ∧ Δmin ∣ Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} ∧ (Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} = ⊤ ↔ Δmin = ⊤)) := by
  intro K _ _ _ E _ _ Δmin
  have hmem : ((Δmin.absNorm : NumberField.RingOfIntegers K)) ∈ Δmin :=
    Ideal.absNorm_mem Δmin
  have hle : Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} ≤ Δmin :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hdvd : Δmin ∣ Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} :=
    Ideal.dvd_iff_le.mpr hle
  refine ⟨hmem, hle, hdvd, ?_⟩
  constructor
  · intro h
    have hone : (1 : NumberField.RingOfIntegers K) ∈ Δmin := by
      have htop : (1 : NumberField.RingOfIntegers K) ∈
          Ideal.span {((Δmin.absNorm : NumberField.RingOfIntegers K))} := by
        simp [h]
      exact hle htop
    exact Ideal.eq_top_of_isUnit_mem Δmin hone isUnit_one
  · intro h
    have hnorm : Δmin.absNorm = 1 := by
      rw [h]
      exact Ideal.absNorm_top
    rw [hnorm]
    simp
