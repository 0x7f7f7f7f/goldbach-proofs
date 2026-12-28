import Mathlib

theorem Conjectures.Bsd.DeltaMinElementNormDvdApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∀ x : NumberField.RingOfIntegers K, x ∈ Δmin → x ≠ 0 → Ideal.absNorm Δmin ∣ Int.natAbs (Algebra.norm ℤ x) ∧ Ideal.absNorm Δmin ≤ Int.natAbs (Algebra.norm ℤ x) ∧ (Int.natAbs (Algebra.norm ℤ x) = Ideal.absNorm Δmin ↔ Ideal.span {x} = Δmin)) := by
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
  refine ⟨hbot, fun x hx hx0 => ?_⟩
  have hle : Ideal.span {x} ≤ Δmin :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hdvd : Δmin ∣ Ideal.span {x} := Ideal.dvd_iff_le.mpr hle
  obtain ⟨J, hJ⟩ := hdvd
  have hspanne : Ideal.span {x} ≠ 0 := by
    simpa using fun h => hx0 (Ideal.span_singleton_eq_bot.mp h)
  have hnormpos : 0 < Int.natAbs (Algebra.norm ℤ x) := by
    rw [← Ideal.absNorm_span_singleton]
    exact Nat.pos_of_ne_zero
      (fun h => hspanne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hfactor : Int.natAbs (Algebra.norm ℤ x) =
      Ideal.absNorm Δmin * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have hdvd2 : Ideal.absNorm Δmin ∣ Int.natAbs (Algebra.norm ℤ x) :=
    ⟨Ideal.absNorm J, hfactor⟩
  have hle2 : Ideal.absNorm Δmin ≤ Int.natAbs (Algebra.norm ℤ x) :=
    Nat.le_of_dvd hnormpos hdvd2
  have heq : Int.natAbs (Algebra.norm ℤ x) = Ideal.absNorm Δmin ↔
      Ideal.span {x} = Δmin := by
    constructor
    · intro h
      have hmul : Ideal.absNorm Δmin * Ideal.absNorm J =
          Ideal.absNorm Δmin * 1 := by
        rw [← hfactor, h, mul_one]
      have hJ1 : Ideal.absNorm J = 1 := Nat.mul_left_cancel hpos hmul
      have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ1
      rw [hJ, hJtop]
      simp
    · intro h
      have h2 : Ideal.absNorm (Ideal.span {x}) = Ideal.absNorm Δmin := by rw [h]
      rwa [Ideal.absNorm_span_singleton] at h2
  exact ⟨hdvd2, hle2, heq⟩
