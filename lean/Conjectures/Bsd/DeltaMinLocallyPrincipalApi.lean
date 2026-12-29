import Mathlib

theorem Conjectures.Bsd.DeltaMinLocallyPrincipalApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ (∀ (p : Ideal (NumberField.RingOfIntegers K)) [p.IsPrime], p ≠ ⊥ → (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))).IsPrincipal ∧ (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≠ ⊥ ∧ (∃ a : Localization.AtPrime p, a ≠ 0 ∧ (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = Ideal.span {a}) ∧ ((Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = ⊤ ↔ ¬ Δmin ≤ p) ∧ (Δmin ≤ p → (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p))) ∧ Δmin.map (algebraMap (NumberField.RingOfIntegers K) K) = ⊤) := by
  classical
  intro K _ _ _ E _ _ Δmin
  have key0 : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key0 _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) := Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have habs : 0 < Δmin.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hbot
  obtain ⟨d, hd, hd0⟩ : ∃ d ∈ Δmin, d ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hbot (le_antisymm (fun x hx => by simpa [h x hx]) bot_le)
  have hdK : algebraMap (NumberField.RingOfIntegers K) K d ≠ 0 := by
    intro h
    exact hd0 (FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers K) K (by rw [h, map_zero]))
  have hlocal : ∀ (p : Ideal (NumberField.RingOfIntegers K)) [p.IsPrime], p ≠ ⊥ →
      (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))).IsPrincipal ∧ (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≠ ⊥ ∧
      (∃ a : Localization.AtPrime p, a ≠ 0 ∧ (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = Ideal.span {a}) ∧
      ((Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = ⊤ ↔ ¬ Δmin ≤ p) ∧
      (Δmin ≤ p → (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
    intro p _ hp0
    haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (NumberField.RingOfIntegers K) hp0 _
    have hprin : (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))).IsPrincipal := IsPrincipalIdealRing.principal _
    have hdloc : algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p) d ≠ 0 := by
      intro h
      exact hd0 (IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
        (by rw [h, map_zero]))
    have hmapbot : (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≠ ⊥ := by
      intro h
      have hmem := Ideal.mem_map_of_mem (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p)) hd
      rw [h] at hmem
      exact hdloc (by simpa using hmem)
    obtain ⟨a, ha⟩ : ∃ a : Localization.AtPrime p, (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = Ideal.span {a} := by
      haveI : (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))).IsPrincipal := hprin
      obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (S := (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))))
      exact ⟨a, ha.trans Ideal.submodule_span_eq⟩
    have ha0 : a ≠ 0 := by
      intro h
      apply hmapbot
      rw [ha, h]
      simp
    have hle : Δmin ≤ p → (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      intro h
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono h
    have htop : (Δmin.map (algebraMap (NumberField.RingOfIntegers K) (Localization.AtPrime p))) = ⊤ ↔ ¬ Δmin ≤ p := by
      constructor
      · intro htop hle'
        have hmax := hle hle'
        rw [htop] at hmax
        exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)).ne_top (top_unique hmax)
      · intro hnot
        obtain ⟨x, hx, hxp⟩ : ∃ x ∈ Δmin, x ∉ p := by
          by_contra h
          apply hnot
          intro y hy
          by_contra hyp
          exact h ⟨y, hy, hyp⟩
        exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
          ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mpr hxp)
    exact ⟨hprin, hmapbot, ⟨a, ha0, ha⟩, htop, hle⟩
  have hfrac : Δmin.map (algebraMap (NumberField.RingOfIntegers K) K) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hd)
      (isUnit_iff_ne_zero.mpr hdK)
  exact ⟨hbot, inferInstance, hcard, habs, hlocal, hfrac⟩
