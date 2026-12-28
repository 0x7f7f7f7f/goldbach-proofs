import Mathlib

theorem Conjectures.Bsd.DeltaMinResidueFrobeniusApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat ≠ 0 → (v.asIdeal.IsMaximal ∧ 2 ≤ Ideal.absNorm v.asIdeal ∧ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal ∧ (∀ a : NumberField.RingOfIntegers K, (Ideal.Quotient.mk v.asIdeal a) ^ Ideal.absNorm v.asIdeal = Ideal.Quotient.mk v.asIdeal a) ∧ ∀ a : NumberField.RingOfIntegers K, a ∉ v.asIdeal → (Ideal.Quotient.mk v.asIdeal a) ^ (Ideal.absNorm v.asIdeal - 1) = 1)) := by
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
  refine ⟨hbot, fun v _ => ?_⟩
  haveI hmax : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (NumberField.RingOfIntegers K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  letI : Fintype (NumberField.RingOfIntegers K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) =
      Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hpos : 0 < Ideal.absNorm v.asIdeal := by
    rw [← hcard]
    exact Fintype.card_pos
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    intro h1
    apply hmax.ne_top
    exact Ideal.absNorm_eq_one_iff.mp h1
  have hge2 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  have hfrob : ∀ a : NumberField.RingOfIntegers K,
      (Ideal.Quotient.mk v.asIdeal a) ^ Ideal.absNorm v.asIdeal =
        Ideal.Quotient.mk v.asIdeal a := by
    intro a
    rw [← hcard]
    exact FiniteField.pow_card (Ideal.Quotient.mk v.asIdeal a)
  have hfermat : ∀ a : NumberField.RingOfIntegers K, a ∉ v.asIdeal →
      (Ideal.Quotient.mk v.asIdeal a) ^ (Ideal.absNorm v.asIdeal - 1) = 1 := by
    intro a ha
    have hne0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk v.asIdeal a) hne0
  exact ⟨hmax, hge2, by rw [Nat.card_eq_fintype_card]; exact hcard, hfrob, hfermat⟩
