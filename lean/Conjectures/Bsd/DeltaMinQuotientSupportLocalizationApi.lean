import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientSupportLocalizationApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ IsArtinianRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = PrimeSpectrum.zeroLocus (Δmin : Set (NumberField.RingOfIntegers K)) ∧ (∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin ≤ p.asIdeal) ∧ (∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Nontrivial (LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin))) ∧ (∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∉ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Subsingleton (LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin))) ∧ (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Finite ∧ IsClosed (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ∅ ↔ Δmin = ⊤) ∧ ((Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Nonempty ↔ Δmin ≠ ⊤) ∧ (∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) → p.asIdeal.IsMaximal ∧ ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal = p.asIdeal) ∧ PrimeSpectrum.vanishingIdeal (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) = Δmin.radical ∧ (∀ f : NumberField.RingOfIntegers K, Subsingleton (LocalizedModule.Away f (NumberField.RingOfIntegers K ⧸ Δmin)) ↔ f ∈ Δmin.radical) ∧ (associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Finite ∧ (∀ I : Ideal (NumberField.RingOfIntegers K), I ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) → I.IsPrime) ∧ (associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ∅ ↔ Δmin = ⊤) ∧ (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (NumberField.RingOfIntegers K)) ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin ≤ v.asIdeal)) := by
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
  have hann : Module.annihilator (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin :=
    Ideal.annihilator_quotient
  have hsupp : Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = PrimeSpectrum.zeroLocus (Δmin : Set (NumberField.RingOfIntegers K)) := by
    rw [Module.support_eq_zeroLocus, hann]
  have hmem : ∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔ Δmin ≤ p.asIdeal := by
    intro p
    rw [hsupp]
    constructor
    · intro hp a ha
      exact hp ha
    · intro hp a ha
      exact hp ha
  have hnontriv : ∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔
      Nontrivial (LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    intro p
    exact Module.mem_support_iff
  have hsubsing : ∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∉ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔
      Subsingleton (LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    intro p
    constructor
    · intro hp
      rcases subsingleton_or_nontrivial
          (LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin)) with h | h
      · exact h
      · exact absurd (Module.mem_support_iff.mpr h) hp
    · intro h hp
      haveI := h
      haveI := Module.mem_support_iff.mp hp
      exact (not_subsingleton_iff_nontrivial
          (α := LocalizedModule p.asIdeal.primeCompl (NumberField.RingOfIntegers K ⧸ Δmin))).mpr
        inferInstance inferInstance
  have hsuppfin : (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Finite := by
    have hfac : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) | v.asIdeal ∣ Δmin}.Finite :=
      Ideal.finite_factors hne
    refine (hfac.image (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (NumberField.RingOfIntegers K)))).subset ?_
    intro p hp
    have hle : Δmin ≤ p.asIdeal := (hmem p).mp hp
    have hpne : p.asIdeal ≠ ⊥ := by
      intro hpb
      apply hbot
      exact le_antisymm (hpb ▸ hle) bot_le
    exact ⟨⟨p.asIdeal, p.isPrime, hpne⟩, Ideal.dvd_iff_le.mpr hle,
      by cases p; rfl⟩
  have hclosed : IsClosed (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) := by
    rw [hsupp]
    exact PrimeSpectrum.isClosed_zeroLocus _
  have hempty : Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ∅ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal Δmin htop
      haveI := hMmax
      have hmemM : (⟨M, hMmax.isPrime⟩ : PrimeSpectrum (NumberField.RingOfIntegers K)) ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) :=
        (hmem _).mpr hMle
      rw [h] at hmemM
      exact hmemM
    · intro htop
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      have hle : Δmin ≤ p.asIdeal := (hmem p).mp hp
      rw [htop] at hle
      exact p.isPrime.ne_top (le_antisymm le_top hle)
  have hnonempty : (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Nonempty ↔ Δmin ≠ ⊤ := by
    rw [Set.nonempty_iff_ne_empty]
    exact not_congr hempty
  have hmax : ∀ p : PrimeSpectrum (NumberField.RingOfIntegers K), p ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) →
      p.asIdeal.IsMaximal ∧ ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), v.asIdeal = p.asIdeal := by
    intro p hp
    have hle : Δmin ≤ p.asIdeal := (hmem p).mp hp
    have hpne : p.asIdeal ≠ ⊥ := by
      intro hpb
      apply hbot
      exact le_antisymm (hpb ▸ hle) bot_le
    have hvmax : p.asIdeal.IsMaximal :=
      (⟨p.asIdeal, p.isPrime, hpne⟩ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)).isMaximal
    exact ⟨hvmax, ⟨p.asIdeal, p.isPrime, hpne⟩, rfl⟩
  have hvanish : PrimeSpectrum.vanishingIdeal (Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)) = Δmin.radical := by
    rw [hsupp]
    exact PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical Δmin
  have haway : ∀ f : NumberField.RingOfIntegers K,
      Subsingleton (LocalizedModule.Away f (NumberField.RingOfIntegers K ⧸ Δmin)) ↔ f ∈ Δmin.radical := by
    intro f
    rw [LocalizedModule.subsingleton_iff_support_subset]
    constructor
    · intro hsub
      rw [← hvanish, PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have hpz : p ∈ PrimeSpectrum.zeroLocus ({f} : Set (NumberField.RingOfIntegers K)) := hsub hp
      exact hpz (Set.mem_singleton f)
    · intro hf p hp
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      rw [hg]
      rw [← hvanish, PrimeSpectrum.mem_vanishingIdeal] at hf
      exact hf p hp
  have hassfin : (associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)).Finite :=
    associatedPrimes.finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin)
  have hassprime : ∀ I : Ideal (NumberField.RingOfIntegers K),
      I ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) → I.IsPrime := by
    intro I hI
    exact IsAssociatedPrime.isPrime hI
  have hassempty : associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) = ∅ ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      have hone : (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) ≠ 0 := by
        intro h10
        apply htop
        rw [Ideal.eq_top_iff_one]
        have h1 : Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K) = 0 := by
          rw [map_one]
          exact h10
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      obtain ⟨P, hP, -⟩ :=
        exists_le_isAssociatedPrime_of_isNoetherianRing (NumberField.RingOfIntegers K) (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) hone
      have hmemP : P ∈ associatedPrimes (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) := hP
      rw [h] at hmemP
      exact hmemP
    · intro htop
      have hone : (1 : (NumberField.RingOfIntegers K ⧸ Δmin)) = 0 := by
        have h1 : (1 : NumberField.RingOfIntegers K) ∈ Δmin := by
          rw [htop]
          exact trivial
        have h2 : Ideal.Quotient.mk Δmin (1 : NumberField.RingOfIntegers K) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr h1
        rw [map_one] at h2
        exact h2
      haveI : Subsingleton (NumberField.RingOfIntegers K ⧸ Δmin) :=
        ⟨fun x y => by
          have hx : x = 0 := by
            calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [hone]
            _ = 0 := mul_zero x
          have hy : y = 0 := by
            calc y = y * 1 := (mul_one y).symm
            _ = y * 0 := by rw [hone]
            _ = 0 := mul_zero y
          rw [hx, hy]⟩
      exact associatedPrimes.eq_empty_of_subsingleton
  have hv : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (NumberField.RingOfIntegers K)) ∈ Module.support (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers K ⧸ Δmin) ↔
      Δmin ≤ v.asIdeal := by
    intro v
    exact hmem _
  exact ⟨hbot, hfin, isArtinian_of_finite, hsupp, hmem, hnontriv, hsubsing,
    hsuppfin, hclosed, hempty, hnonempty, hmax, hvanish, haway, hassfin,
    hassprime, hassempty, hv⟩
