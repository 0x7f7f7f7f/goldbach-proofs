import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientNilradicalSemisimpleApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Finite (MaximalSpectrum (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ Finite (PrimeSpectrum (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ P : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), P.IsPrime ↔ P.IsMaximal) ∧ nilradical (NumberField.RingOfIntegers K ⧸ Δmin) = ⨅ M : MaximalSpectrum (NumberField.RingOfIntegers K ⧸ Δmin), M.asIdeal ∧ (∀ n : ℕ, nilradical (NumberField.RingOfIntegers K ⧸ Δmin) ^ n = ⨅ M : MaximalSpectrum (NumberField.RingOfIntegers K ⧸ Δmin), M.asIdeal ^ n) ∧ Nonempty (((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) ≃+* Π M : MaximalSpectrum (NumberField.RingOfIntegers K ⧸ Δmin), (NumberField.RingOfIntegers K ⧸ Δmin) ⧸ M.asIdeal) ∧ (∀ n : ℕ, Nonempty (((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin) ^ n) ≃+* Π M : MaximalSpectrum (NumberField.RingOfIntegers K ⧸ Δmin), (NumberField.RingOfIntegers K ⧸ Δmin) ⧸ M.asIdeal ^ n)) ∧ IsNilpotent (nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ x : (NumberField.RingOfIntegers K ⧸ Δmin), x ∈ nilradical (NumberField.RingOfIntegers K ⧸ Δmin) ↔ IsNilpotent x) ∧ IsReduced ((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ IsSemisimpleRing ((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ IsNilpotent (Ring.jacobson (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ IsSemisimpleRing ((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ Ring.jacobson (NumberField.RingOfIntegers K ⧸ Δmin))) := by
  classical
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
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  haveI := hfin
  haveI : IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) := isArtinian_of_finite
  have hred : IsReduced ((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    constructor
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn⟩ := hx
    have hyn : y ^ n ∈ nilradical (NumberField.RingOfIntegers K ⧸ Δmin) := by
      have h0 : Ideal.Quotient.mk (nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) (y ^ n) = 0 := by
        rw [map_pow]
        exact hn
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨m, hm⟩ := mem_nilradical.mp hyn
    have hy : y ∈ nilradical (NumberField.RingOfIntegers K ⧸ Δmin) :=
      mem_nilradical.mpr ⟨n * m, by rw [pow_mul]; exact hm⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  haveI := hred
  have hnil : IsNilpotent (nilradical (NumberField.RingOfIntegers K ⧸ Δmin)) :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr le_rfl
  exact ⟨hbot, hfin, isArtinian_of_finite, inferInstance, inferInstance,
    inferInstance, fun P => IsArtinianRing.isPrime_iff_isMaximal P,
    IsArtinianRing.nilradical_eq_iInf (NumberField.RingOfIntegers K ⧸ Δmin),
    fun n => IsArtinianRing.nilradical_pow_eq_iInf (NumberField.RingOfIntegers K ⧸ Δmin) n,
    ⟨(IsArtinianRing.quotNilradicalEquivPi (NumberField.RingOfIntegers K ⧸ Δmin)).toRingEquiv⟩,
    fun n => ⟨(IsArtinianRing.quotNilradicalPowEquivPi (NumberField.RingOfIntegers K ⧸ Δmin) n).toRingEquiv⟩,
    hnil, fun x => mem_nilradical, hred,
    IsArtinianRing.isSemisimpleRing_of_isReduced ((NumberField.RingOfIntegers K ⧸ Δmin) ⧸ nilradical (NumberField.RingOfIntegers K ⧸ Δmin)),
    IsSemiprimaryRing.isNilpotent,
    IsSemiprimaryRing.isSemisimpleRing⟩
