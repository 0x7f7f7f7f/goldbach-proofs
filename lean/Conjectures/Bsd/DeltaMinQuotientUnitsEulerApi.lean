import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientUnitsEulerApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ 0 < Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ ≤ Ideal.absNorm Δmin ∧ (Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = Ideal.absNorm Δmin ↔ Δmin = ⊤) ∧ (∀ u : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ, u ^ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = 1) ∧ ∀ a : NumberField.RingOfIntegers K, IsCoprime (Ideal.span {a}) Δmin → (Ideal.Quotient.mk Δmin a) ^ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = 1) := by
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
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  letI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
  haveI : Finite (NumberField.RingOfIntegers K ⧸ Δmin)ˣ :=
    Finite.of_injective _ Units.val_injective
  letI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin)ˣ := Fintype.ofFinite _
  haveI : Nonempty (NumberField.RingOfIntegers K ⧸ Δmin)ˣ := ⟨1⟩
  have hcard : Fintype.card (NumberField.RingOfIntegers K ⧸ Δmin) =
      Ideal.absNorm Δmin := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hpos : 0 < Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hle : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ ≤
      Ideal.absNorm Δmin := by
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact Fintype.card_le_of_injective _ Units.val_injective
  have hstrict : Δmin ≠ ⊤ →
      Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ < Ideal.absNorm Δmin := by
    intro htop
    have h10 : (1 : NumberField.RingOfIntegers K ⧸ Δmin) ≠ 0 := by
      intro h
      apply htop
      have hmem : (1 : NumberField.RingOfIntegers K) ∈ Δmin := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa using h
      exact Ideal.eq_top_of_isUnit_mem Δmin hmem isUnit_one
    have hnotsurj : ¬ Function.Surjective
        (Units.val : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ →
          NumberField.RingOfIntegers K ⧸ Δmin) := by
      intro hsurj
      obtain ⟨u, hu⟩ := hsurj 0
      apply h10
      calc (1 : NumberField.RingOfIntegers K ⧸ Δmin) =
            (u : NumberField.RingOfIntegers K ⧸ Δmin) *
              ((u⁻¹ : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ) :
                NumberField.RingOfIntegers K ⧸ Δmin) := by simp
        _ = 0 := by rw [hu]; simp
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact Fintype.card_lt_of_injective_not_surjective _
      Units.val_injective hnotsurj
  have heqiff : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ =
      Ideal.absNorm Δmin ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      have hlt := hstrict htop
      omega
    · intro h
      have hnorm : Ideal.absNorm Δmin = 1 := by
        rw [h]
        exact Ideal.absNorm_top
      omega
  have hpow : ∀ u : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ,
      u ^ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = 1 := by
    intro u
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have heuler : ∀ a : NumberField.RingOfIntegers K,
      IsCoprime (Ideal.span {a}) Δmin →
      (Ideal.Quotient.mk Δmin a) ^
        Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = 1 := by
    intro a hcop
    obtain ⟨s, hs, t, ht, hst⟩ := Ideal.isCoprime_iff_exists.mp hcop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hs
    have hmk : Ideal.Quotient.mk Δmin a * Ideal.Quotient.mk Δmin c = 1 := by
      have h1 : Ideal.Quotient.mk Δmin (a * c + t) = 1 := by
        have hsum : a * c + t = 1 := by
          rw [← hc]
          exact hst
        rw [hsum]
        simp
      have ht0 : Ideal.Quotient.mk Δmin t = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ht
      simpa [map_add, map_mul, ht0] using h1
    let u : (NumberField.RingOfIntegers K ⧸ Δmin)ˣ :=
      ⟨Ideal.Quotient.mk Δmin a, Ideal.Quotient.mk Δmin c, hmk,
        by rw [mul_comm]; exact hmk⟩
    have hu : u ^ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin)ˣ = 1 := hpow u
    have hval := congrArg Units.val hu
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    exact hval
  exact ⟨hbot, hfin, hpos, hle, heqiff, hpow, heuler⟩
