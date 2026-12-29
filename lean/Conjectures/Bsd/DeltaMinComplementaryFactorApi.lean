import Mathlib

theorem Conjectures.Bsd.DeltaMinComplementaryFactorApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ ∀ a ∈ Δmin, a ≠ 0 → ∃ J : Ideal (NumberField.RingOfIntegers K), Ideal.span {a} = Δmin * J ∧ J ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ J) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ J) = J.absNorm ∧ 0 < J.absNorm ∧ |Algebra.norm ℚ (a : K)| = ((Δmin.absNorm * J.absNorm : ℕ) : ℚ) ∧ (J = ⊤ ↔ Ideal.span {a} = Δmin) ∧ (J.absNorm = 1 ↔ Ideal.span {a} = Δmin) ∧ ∀ J' : Ideal (NumberField.RingOfIntegers K), Ideal.span {a} = Δmin * J' → J' = J) := by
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
  refine ⟨hbot, inferInstance, hcard, habs, ?_⟩
  intro a ha ha0
  have hle : Ideal.span {a} ≤ Δmin := (Ideal.span_singleton_le_iff_mem Δmin).mpr ha
  obtain ⟨J, hJ⟩ := (Ideal.dvd_iff_le).mpr hle
  have hspan : Ideal.span {a} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact ha0
  have hJbot : J ≠ ⊥ := by
    intro h
    apply hspan
    rw [hJ, h]
    simp
  haveI : Finite (NumberField.RingOfIntegers K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot _ hJbot
  have hcardJ : Nat.card (NumberField.RingOfIntegers K ⧸ J) = J.absNorm := by
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ J) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have habsJ : 0 < J.absNorm := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hJbot
  have hnorm : |Algebra.norm ℚ (a : K)| = ((Δmin.absNorm * J.absNorm : ℕ) : ℚ) := by
    have h1 : (Ideal.span {a}).absNorm = (Algebra.norm ℤ a).natAbs :=
      Ideal.absNorm_span_singleton a
    have h2 : |Algebra.norm ℚ (a : K)| = ((Algebra.norm ℤ a).natAbs : ℚ) := by
      rw [← Algebra.coe_norm_int]
      simp
    rw [h2, ← h1, hJ]
    exact_mod_cast map_mul Ideal.absNorm Δmin J
  have htop : J = ⊤ ↔ Ideal.span {a} = Δmin := by
    constructor
    · intro h
      rw [hJ, h]
      simp
    · intro h
      have h4 : Δmin * J = Δmin * ⊤ := by
        rw [← hJ, h]
        simp
      exact mul_left_cancel₀ hne h4
  have hone : J.absNorm = 1 ↔ Ideal.span {a} = Δmin := by
    rw [Ideal.absNorm_eq_one_iff]
    exact htop
  refine ⟨J, hJ, hJbot, inferInstance, hcardJ, habsJ, hnorm, htop, hone, ?_⟩
  intro J' hJ'
  have h5 : Δmin * J' = Δmin * J := by
    rw [← hJ', hJ]
  exact mul_left_cancel₀ hne h5
