import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientPrincipalIdealRingApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ IsPrincipalIdealRing (NumberField.RingOfIntegers K ⧸ Δmin) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), J.IsPrincipal) ∧ (∀ J : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), ∃ a : NumberField.RingOfIntegers K, J = Ideal.span {Ideal.Quotient.mk Δmin a}) ∧ (∀ I : Ideal (NumberField.RingOfIntegers K), Δmin ≤ I → ∃ b ∈ I, I = Ideal.span {b} ⊔ Δmin) ∧ (∀ x y : (NumberField.RingOfIntegers K ⧸ Δmin), ∃ d : (NumberField.RingOfIntegers K ⧸ Δmin), Ideal.span {x, y} = Ideal.span {d})) := by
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
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have habs : 0 < Δmin.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hbot
  have hover : ∀ I : Ideal (NumberField.RingOfIntegers K), Δmin ≤ I →
      ∃ b ∈ I, I = Ideal.span {b} ⊔ Δmin := by
    intro I hI
    obtain ⟨b, hb⟩ := IsDedekindDomain.exists_sup_span_eq hI hne
    refine ⟨b, ?_, by rw [← hb, sup_comm]⟩
    have hle : Ideal.span {b} ≤ I := by
      rw [← hb]
      exact le_sup_right
    exact hle (Ideal.subset_span rfl)
  have hprin : ∀ J : Ideal (NumberField.RingOfIntegers K ⧸ Δmin), J.IsPrincipal := by
    intro J
    have hΔI : Δmin ≤ J.comap (Ideal.Quotient.mk Δmin) := by
      intro x hx
      show Ideal.Quotient.mk Δmin x ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact J.zero_mem
    obtain ⟨b, -, hb⟩ := hover _ hΔI
    refine ⟨Ideal.Quotient.mk Δmin b, ?_⟩
    have hmap : Ideal.map (Ideal.Quotient.mk Δmin)
        (J.comap (Ideal.Quotient.mk Δmin)) = J :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J
    rw [hb, Ideal.map_sup, Ideal.map_span] at hmap
    simp only [Set.image_singleton, Ideal.map_quotient_self, sup_bot_eq] at hmap
    exact hmap.symm
  have hpir : IsPrincipalIdealRing (NumberField.RingOfIntegers K ⧸ Δmin) := ⟨hprin⟩
  have hgen : ∀ J : Ideal (NumberField.RingOfIntegers K ⧸ Δmin),
      ∃ a : NumberField.RingOfIntegers K,
        J = Ideal.span {Ideal.Quotient.mk Δmin a} := by
    intro J
    obtain ⟨d, hd⟩ := hprin J
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨a, hd⟩
  have hpair : ∀ x y : NumberField.RingOfIntegers K ⧸ Δmin,
      ∃ d : NumberField.RingOfIntegers K ⧸ Δmin,
        Ideal.span {x, y} = Ideal.span {d} := by
    intro x y
    obtain ⟨d, hd⟩ := hprin (Ideal.span {x, y})
    exact ⟨d, hd⟩
  exact ⟨hbot, inferInstance, hcard, habs, hpir, hprin, hgen, hover, hpair⟩
