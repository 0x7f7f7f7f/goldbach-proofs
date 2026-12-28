import Mathlib

theorem Conjectures.Bsd.DeltaMinOverIdealAbsNormApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J → Ideal.absNorm J ∣ Ideal.absNorm Δmin ∧ Ideal.absNorm J ≤ Ideal.absNorm Δmin ∧ (Ideal.absNorm J = Ideal.absNorm Δmin ↔ J = Δmin) ∧ (Δmin < J → Ideal.absNorm J < Ideal.absNorm Δmin)) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  refine ⟨hbot, fun J hle => ?_⟩
  have hdvd : J ∣ Δmin := Ideal.dvd_iff_le.mpr hle
  obtain ⟨I, hI⟩ := hdvd
  have hfactor : Ideal.absNorm Δmin = Ideal.absNorm J * Ideal.absNorm I := by
    rw [hI, map_mul]
  have hdvd2 : Ideal.absNorm J ∣ Ideal.absNorm Δmin :=
    ⟨Ideal.absNorm I, hfactor⟩
  have hle2 : Ideal.absNorm J ≤ Ideal.absNorm Δmin :=
    Nat.le_of_dvd hpos hdvd2
  have heq : Ideal.absNorm J = Ideal.absNorm Δmin ↔ J = Δmin := by
    constructor
    · intro h
      have hJpos : 0 < Ideal.absNorm J := by
        rw [h]; exact hpos
      have hmul : Ideal.absNorm J * Ideal.absNorm I =
          Ideal.absNorm J * 1 := by
        rw [← hfactor, ← h, mul_one]
      have hI1 : Ideal.absNorm I = 1 := Nat.mul_left_cancel hJpos hmul
      have hItop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hI1
      rw [hI, hItop]
      simp
    · intro h
      rw [h]
  have hstrict : Δmin < J → Ideal.absNorm J < Ideal.absNorm Δmin := by
    intro hlt
    refine lt_of_le_of_ne hle2 (fun h => ?_)
    have hJeq : J = Δmin := heq.mp h
    exact absurd hJeq.symm (ne_of_lt hlt)
  exact ⟨hdvd2, hle2, heq, hstrict⟩
