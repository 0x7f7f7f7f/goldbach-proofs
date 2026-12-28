import Mathlib

theorem Conjectures.Bsd.DeltaMinLocalPrimePowerDvdApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ({v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) | (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0}.Finite → (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ∣ Δmin) ∧ (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 → Δmin ≤ v.asIdeal ∧ Δmin ≠ ⊤) ∧ (Δmin = ⊤ ↔ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat = 0))) := by
  intro K _ _ _ E _ _ Δmin
  classical
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  refine ⟨hbot, fun hfin => ?_⟩
  have hsub : Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ⊆ {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) | (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0} := by
    intro v hv
    simp only [Function.mem_mulSupport, ne_eq, Set.mem_setOf_eq] at hv ⊢
    intro h0
    apply hv
    rw [h0, pow_zero]
  have hprod : Δmin = ∏ v ∈ hfin.toFinset, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat :=
    finprod_eq_prod_of_mulSupport_subset _ (by simpa using hsub)
  have hdvd : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ∣ Δmin := by
    intro v
    by_cases hv : (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat = 0
    · rw [hv, pow_zero]
      exact one_dvd _
    · have hmem : v ∈ hfin.toFinset := by simpa using hv
      rw [hprod, ← Finset.mul_prod_erase _ _ hmem]
      exact ⟨_, rfl⟩
  have hle : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 → Δmin ≤ v.asIdeal ∧ Δmin ≠ ⊤ := by
    intro v hv
    have h1 : Δmin ≤ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := Ideal.dvd_iff_le.mp (hdvd v)
    obtain ⟨n, hn⟩ : ∃ n, (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat = n + 1 := ⟨(-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat - 1, by omega⟩
    have hd : v.asIdeal ∣ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat :=
      ⟨v.asIdeal ^ n, by rw [hn, pow_succ']⟩
    have h2 : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≤ v.asIdeal := Ideal.dvd_iff_le.mp hd
    have h3 : Δmin ≤ v.asIdeal := le_trans h1 h2
    refine ⟨h3, fun htop => ?_⟩
    have h4 : (⊤ : Ideal (NumberField.RingOfIntegers K)) ≤ v.asIdeal := htop ▸ h3
    exact v.isMaximal.ne_top (top_unique h4)
  have htopiff : Δmin = ⊤ ↔ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat = 0 := by
    constructor
    · intro htop v
      by_contra hv
      exact (hle v hv).2 htop
    · intro hall
      have hempty : hfin.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hv' : (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 := by simpa using hv
        exact hv' (hall v)
      have hone : Δmin = 1 := by
        rw [hprod, hempty, Finset.prod_empty]
      rw [hone]
      exact Ideal.one_eq_top
  exact ⟨hdvd, hle, htopiff⟩
