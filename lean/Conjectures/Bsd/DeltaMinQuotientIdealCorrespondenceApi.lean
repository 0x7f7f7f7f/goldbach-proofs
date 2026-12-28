import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientIdealCorrespondenceApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Function.Surjective (Ideal.Quotient.mk Δmin) ∧ (∀ x : NumberField.RingOfIntegers K, Ideal.Quotient.mk Δmin x = 0 ↔ x ∈ Δmin) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Ideal.comap (Ideal.Quotient.mk Δmin) (Ideal.map (Ideal.Quotient.mk Δmin) J) = J ⊔ Δmin) ∧ (∀ I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Ideal.map (Ideal.Quotient.mk Δmin) (Ideal.comap (Ideal.Quotient.mk Δmin) I) = I ∧ Δmin ≤ Ideal.comap (Ideal.Quotient.mk Δmin) I) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Δmin ≤ J → Ideal.comap (Ideal.Quotient.mk Δmin) (Ideal.map (Ideal.Quotient.mk Δmin) J) = J) ∧ Ideal.map (Ideal.Quotient.mk Δmin) Δmin = ⊥ ∧ Ideal.map (Ideal.Quotient.mk Δmin) ⊤ = ⊤ ∧ Ideal.comap (Ideal.Quotient.mk Δmin) ⊥ = Δmin ∧ Ideal.comap (Ideal.Quotient.mk Δmin) ⊤ = ⊤ ∧ (∀ I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), I = ⊥ ↔ Ideal.comap (Ideal.Quotient.mk Δmin) I = Δmin) ∧ (∀ I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), I = ⊤ ↔ Ideal.comap (Ideal.Quotient.mk Δmin) I = ⊤) ∧ (∀ J₁ J₂ : Ideal (NumberField.RingOfIntegers K), Ideal.map (Ideal.Quotient.mk Δmin) (J₁ ⊔ J₂) = Ideal.map (Ideal.Quotient.mk Δmin) J₁ ⊔ Ideal.map (Ideal.Quotient.mk Δmin) J₂) ∧ ∀ I₁ I₂ : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Ideal.comap (Ideal.Quotient.mk Δmin) (I₁ ⊓ I₂) = Ideal.comap (Ideal.Quotient.mk Δmin) I₁ ⊓ Ideal.comap (Ideal.Quotient.mk Δmin) I₂) := by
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
  have hsurj : Function.Surjective (Ideal.Quotient.mk Δmin) := Ideal.Quotient.mk_surjective
  have hzero : ∀ x : NumberField.RingOfIntegers K, Ideal.Quotient.mk Δmin x = 0 ↔ x ∈ Δmin :=
    fun x => Ideal.Quotient.eq_zero_iff_mem
  have hcomapmap : ∀ J : Ideal (NumberField.RingOfIntegers K), Ideal.comap (Ideal.Quotient.mk Δmin) (Ideal.map (Ideal.Quotient.mk Δmin) J) = J ⊔ Δmin := by
    intro J
    have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk Δmin) hsurj J
    have hb : Ideal.comap (Ideal.Quotient.mk Δmin) ⊥ = Δmin := by
      ext x
      rw [Ideal.mem_comap]
      simp [hzero x]
    rwa [hb] at h
  have hmapcomap : ∀ I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Ideal.map (Ideal.Quotient.mk Δmin) (Ideal.comap (Ideal.Quotient.mk Δmin) I) = I :=
    fun I => Ideal.map_comap_of_surjective (Ideal.Quotient.mk Δmin) hsurj I
  have hlecomap : ∀ I : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), Δmin ≤ Ideal.comap (Ideal.Quotient.mk Δmin) I := by
    intro I x hx
    rw [Ideal.mem_comap, (hzero x).mpr hx]
    exact I.zero_mem
  have hcomapbot : Ideal.comap (Ideal.Quotient.mk Δmin) ⊥ = Δmin := by
    ext x
    rw [Ideal.mem_comap]
    simp [hzero x]
  have hmapself : Ideal.map (Ideal.Quotient.mk Δmin) Δmin = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Ideal.map_le_iff_le_comap, hcomapbot]
  have hmaptop : Ideal.map (Ideal.Quotient.mk Δmin) ⊤ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk Δmin) (show (1 : NumberField.RingOfIntegers K) ∈ (⊤ : Ideal (NumberField.RingOfIntegers K)) from trivial)
    simpa using h1
  have hcomaptop : Ideal.comap (Ideal.Quotient.mk Δmin) ⊤ = ⊤ := by
    ext x
    simp
  refine ⟨hbot, hsurj, hzero, hcomapmap,
    fun I => ⟨hmapcomap I, hlecomap I⟩, fun J hJ => ?_,
    hmapself, hmaptop, hcomapbot, hcomaptop,
    fun I => ⟨fun h => by rw [h]; exact hcomapbot,
      fun h => by rw [← hmapcomap I, h]; exact hmapself⟩,
    fun I => ⟨fun h => by rw [h]; exact hcomaptop,
      fun h => by rw [← hmapcomap I, h]; exact hmaptop⟩,
    fun J₁ J₂ => Ideal.map_sup _ _ _,
    fun I₁ I₂ => ?_⟩
  · rw [hcomapmap J, sup_eq_left.mpr hJ]
  · ext x
    simp [Ideal.mem_comap]
