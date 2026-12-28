import Mathlib

theorem Conjectures.Bsd.DeltaMinQuotientCharApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ≠ 0 ∧ ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ∣ Ideal.absNorm Δmin ∧ ((ringChar (NumberField.RingOfIntegers K ⧸ Δmin) : NumberField.RingOfIntegers K)) ∈ Δmin ∧ (ringChar (NumberField.RingOfIntegers K ⧸ Δmin) = 1 ↔ Δmin = ⊤) ∧ (Δmin ≠ ⊤ → 2 ≤ ringChar (NumberField.RingOfIntegers K ⧸ Δmin)) ∧ (∀ p : ℕ, p.Prime → (p ∣ ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ↔ p ∣ Ideal.absNorm Δmin))) := by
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
  have hcard : Fintype.card (NumberField.RingOfIntegers K ⧸ Δmin) = Ideal.absNorm Δmin := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : CharP (NumberField.RingOfIntegers K ⧸ Δmin)
      (ringChar (NumberField.RingOfIntegers K ⧸ Δmin)) := ringChar.charP _
  have hnorm0 : ((Ideal.absNorm Δmin : NumberField.RingOfIntegers K ⧸ Δmin)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Δmin)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem Δmin)
  have hdvd : ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ∣ Ideal.absNorm Δmin :=
    ringChar.dvd hnorm0
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hchar0 : ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ≠ 0 := by
    intro h
    rw [h] at hdvd
    have hz : Ideal.absNorm Δmin = 0 := zero_dvd_iff.mp hdvd
    omega
  have hmem : ((ringChar (NumberField.RingOfIntegers K ⧸ Δmin) :
      NumberField.RingOfIntegers K)) ∈ Δmin := by
    have h0 : ((ringChar (NumberField.RingOfIntegers K ⧸ Δmin) :
        NumberField.RingOfIntegers K ⧸ Δmin)) = 0 :=
      CharP.cast_eq_zero _ _
    rw [← map_natCast (Ideal.Quotient.mk Δmin)] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hiff : ringChar (NumberField.RingOfIntegers K ⧸ Δmin) = 1 ↔ Δmin = ⊤ := by
    constructor
    · intro h
      rw [h] at hmem
      exact Ideal.eq_top_of_isUnit_mem Δmin (by simpa using hmem) isUnit_one
    · intro h
      have h1 : ((1 : ℕ) : NumberField.RingOfIntegers K ⧸ Δmin) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk Δmin)]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [h]
        exact Submodule.mem_top
      have hdvd1 : ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ∣ 1 :=
        ringChar.dvd h1
      exact Nat.dvd_one.mp hdvd1
  have hge : Δmin ≠ ⊤ → 2 ≤ ringChar (NumberField.RingOfIntegers K ⧸ Δmin) := by
    intro htop
    have hne1 : ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ≠ 1 :=
      fun h => htop (hiff.mp h)
    omega
  have hprime : ∀ p : ℕ, p.Prime →
      (p ∣ ringChar (NumberField.RingOfIntegers K ⧸ Δmin) ↔ p ∣ Ideal.absNorm Δmin) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    rw [← hcard]
    exact prime_dvd_char_iff_dvd_card p
  exact ⟨hbot, hfin, hchar0, hdvd, hmem, hiff, hge, hprime⟩
