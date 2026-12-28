import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientCrtDecompositionApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∃ (s : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (e : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℕ), (∀ v ∈ s, 0 < e v) ∧ (∀ v ∈ s, e v = (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ∧ Δmin = ∏ v ∈ s, v.asIdeal ^ e v ∧ Δmin = ⨅ v ∈ s, v.asIdeal ^ e v ∧ (∀ v ∈ s, ∀ w ∈ s, v ≠ w → IsCoprime (v.asIdeal ^ e v) (w.asIdeal ^ e w)) ∧ Nonempty ((NumberField.RingOfIntegers K ⧸ Δmin) ≃+* Π v : s, (NumberField.RingOfIntegers K ⧸ v.1.asIdeal ^ e v.1)) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = ∏ v : s, Nat.card (NumberField.RingOfIntegers K ⧸ v.1.asIdeal ^ e v.1) ∧ (∀ v, v.asIdeal ∣ Δmin ↔ v ∈ s) ∧ ∀ v ∈ s, Finite (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ e v) ∧ v.asIdeal ^ e v ≠ ⊥ ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ e v) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ e v)) := by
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
  have hmax : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal.IsMaximal :=
    fun v => v.isPrime.isMaximal v.ne_bot
  have hext : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal = w.asIdeal → v = w := by
    intro v w h
    obtain ⟨p, hp, hp0⟩ := v
    obtain ⟨q, hq, hq0⟩ := w
    simp only [] at h
    subst h
    rfl
  have hcop1 : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
    intro v w hvw
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra htop
    have heq := (hmax v).eq_of_le htop le_sup_left
    have hwle : w.asIdeal ≤ v.asIdeal := by
      have h1 : w.asIdeal ≤ v.asIdeal ⊔ w.asIdeal := le_sup_right
      rw [← heq] at h1
      exact h1
    have hEqIdeal : w.asIdeal = v.asIdeal :=
      (hmax w).eq_of_le (hmax v).ne_top hwle
    exact hvw (hext v w hEqIdeal.symm)
  have hcopPow : ∀ v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v ≠ w →
      IsCoprime (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat) :=
    fun v w hvw => (hcop1 v w hvw).pow
  obtain ⟨s, hsprod, hspos⟩ : ∃ s : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      Δmin = ∏ v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ∧ ∀ v ∈ s, 0 < (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    by_cases hsupp :
        (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).Finite
    · refine ⟨hsupp.toFinset, ?_, ?_⟩
      · exact finprod_eq_prod_of_mulSupport_subset _
          (fun v hv => hsupp.mem_toFinset.mpr hv)
      · intro v hv
        have hv' : v ∈ Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat :=
          hsupp.mem_toFinset.mp hv
        rw [Function.mem_mulSupport] at hv'
        rcases Nat.eq_zero_or_pos ((-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) with h0 | hpos
        · rw [h0, pow_zero] at hv'
          exact absurd rfl hv'
        · exact hpos
    · refine ⟨∅, ?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩
      rw [Finset.prod_empty]
      exact finprod_of_infinite_mulSupport hsupp
  have hprodInf : ∀ t : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
        IsCoprime (v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) (w.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers K)).valuation (w.adicCompletion K) ((E.baseChange (w.adicCompletion K)).minimal (w.adicCompletionIntegers K)).Δ)).toNat)) →
      (∏ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) = ⨅ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simp [Ideal.one_eq_top]
    | @insert a t ha ih =>
      intro hcop
      have hcopProd : IsCoprime (a.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (a.adicCompletionIntegers K)).valuation (a.adicCompletion K) ((E.baseChange (a.adicCompletion K)).minimal (a.adicCompletionIntegers K)).Δ)).toNat)
          (∏ v ∈ t, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) :=
        IsCoprime.prod_right (fun v hv =>
          hcop a (Finset.mem_insert_self a t) v (Finset.mem_insert_of_mem hv)
            (fun h => ha (h ▸ hv)))
      rw [Finset.prod_insert ha, Ideal.mul_eq_inf_of_isCoprime hcopProd,
        ih (fun v hv w hw => hcop v (Finset.mem_insert_of_mem hv) w
          (Finset.mem_insert_of_mem hw)), Finset.iInf_insert]
  have hinf : Δmin = ⨅ v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat := by
    rw [hsprod]
    exact hprodInf s (fun v _ w _ hvw => hcopPow v w hvw)
  have hequiv : (NumberField.RingOfIntegers K ⧸ Δmin) ≃+*
      Π v : s, (NumberField.RingOfIntegers K ⧸ v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) := by
    have hsub : (⨅ v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) = ⨅ v : s, v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat := by
      apply le_antisymm
      · apply le_iInf
        intro v
        exact (iInf_le (fun v => ⨅ _ : v ∈ s, v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) v.1).trans
          (iInf_le (fun _ : v.1 ∈ s => v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) v.2)
      · apply le_iInf
        intro v
        apply le_iInf
        intro hv
        exact iInf_le (fun v : s => v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) ⟨v, hv⟩
    rw [hinf, hsub]
    have hpair : Pairwise (fun v w : s =>
        IsCoprime (v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) (w.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (w.1.adicCompletionIntegers K)).valuation (w.1.adicCompletion K) ((E.baseChange (w.1.adicCompletion K)).minimal (w.1.adicCompletionIntegers K)).Δ)).toNat)) :=
      fun v w hvw => hcopPow v.1 w.1 (fun h => hvw (Subtype.ext h))
    exact Ideal.quotientInfRingEquivPiQuotient
      (fun v : s => v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) hpair
  have hfinfactor : ∀ v ∈ s, Finite (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ∧ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊥ ∧
      IsArtinianRing (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) ∧ IsNoetherianRing (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) := by
    intro v _
    have hbotpow : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊥ := by
      have h1 : v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 :=
        pow_ne_zero _ (by simpa using v.ne_bot)
      simpa using h1
    have hfinp : Finite (NumberField.RingOfIntegers K ⧸ v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ hbotpow
    haveI := hfinp
    exact ⟨hfinp, hbotpow, isArtinian_of_finite, inferInstance⟩
  haveI : ∀ v : s, Finite (NumberField.RingOfIntegers K ⧸ v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) :=
    fun v => (hfinfactor v.1 v.2).1
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) =
      ∏ v : s, Nat.card (NumberField.RingOfIntegers K ⧸ v.1.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.1.adicCompletionIntegers K)).valuation (v.1.adicCompletion K) ((E.baseChange (v.1.adicCompletion K)).minimal (v.1.adicCompletionIntegers K)).Δ)).toNat) := by
    rw [Nat.card_congr hequiv.toEquiv, Nat.card_pi]
  have hdvd : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal ∣ Δmin ↔ v ∈ s := by
    intro v
    constructor
    · intro hd
      rw [hsprod] at hd
      have hprime : Prime v.asIdeal :=
        Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨w, hw, hdw⟩ := hprime.exists_mem_finset_dvd hd
      have hdvw : v.asIdeal ∣ w.asIdeal := hprime.dvd_of_dvd_pow hdw
      have hwle : w.asIdeal ≤ v.asIdeal := Ideal.dvd_iff_le.mp hdvw
      have hEqIdeal : w.asIdeal = v.asIdeal :=
        (hmax w).eq_of_le (hmax v).ne_top hwle
      have hvw : v = w := hext v w hEqIdeal.symm
      exact hvw ▸ hw
    · intro hv
      rw [hsprod]
      exact dvd_trans (dvd_pow_self v.asIdeal (Nat.pos_iff_ne_zero.mp (hspos v hv)))
        (Finset.dvd_prod_of_mem _ hv)
  exact ⟨hbot, s, fun v => (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat, hspos, fun v _ => rfl, hsprod, hinf,
    fun v _ w _ hvw => hcopPow v w hvw, ⟨hequiv⟩, hcard, hdvd, hfinfactor⟩
