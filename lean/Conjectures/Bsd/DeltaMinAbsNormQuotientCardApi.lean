import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormQuotientCardApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) ∧ (Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = 1 ↔ Δmin = ⊤) ∧ (Δmin ≠ ⊤ → 2 ≤ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin))) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hpos : 0 < Δmin.absNorm := Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ Δmin) :=
    Ideal.finiteQuotientOfFreeOfNeBot Δmin hbot
  letI : Fintype (NumberField.RingOfIntegers K ⧸ Δmin) := Fintype.ofFinite _
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hiff : Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = 1 ↔ Δmin = ⊤ := by
    rw [hcard]
    constructor
    · intro h
      have hmem : ((Δmin.absNorm : NumberField.RingOfIntegers K)) ∈ Δmin :=
        Ideal.absNorm_mem Δmin
      rw [h] at hmem
      exact Ideal.eq_top_of_isUnit_mem Δmin (by simpa using hmem) isUnit_one
    · intro h
      rw [h]
      exact Ideal.absNorm_top
  refine ⟨hfin, hcard, ?_, hiff, ?_⟩
  · rw [hcard]
    exact hpos
  · intro htop
    rw [hcard]
    have h1 : Δmin.absNorm ≠ 1 := fun h => htop (hiff.mp (by rw [hcard]; exact h))
    omega
