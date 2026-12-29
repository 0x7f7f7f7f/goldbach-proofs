import Mathlib

theorem Conjectures.Bsd.DeltaMinMinkowskiApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ 0 < Δmin.absNorm ∧ NumberField.discr K ≠ 0 ∧ 0 < ((Δmin.absNorm : ℝ) * (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * ((Module.finrank ℚ K).factorial : ℝ) / ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)|) ∧ ∃ a ∈ Δmin, a ≠ 0 ∧ (|Algebra.norm ℚ (a : K)| : ℝ) ≤ ((Δmin.absNorm : ℝ) * (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * ((Module.finrank ℚ K).factorial : ℝ) / ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)|) ∧ Ideal.span {a} ≤ Δmin) := by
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
  have hdiscr : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hfin : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hbnd : 0 < ((Δmin.absNorm : ℝ) * (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * ((Module.finrank ℚ K).factorial : ℝ) / ((Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
    apply mul_pos
    · apply div_pos
      · apply mul_pos
        · apply mul_pos
          · exact_mod_cast habs
          · apply pow_pos
            exact div_pos (by norm_num) Real.pi_pos
        · exact_mod_cast Nat.factorial_pos _
      · apply pow_pos
        exact_mod_cast hfin
    · rw [Real.sqrt_pos]
      rw [abs_pos]
      exact_mod_cast hdiscr
  obtain ⟨x, hx, hx0, hbound⟩ :=
    NumberField.exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K
      (FractionalIdeal.mk0 K ⟨Δmin, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩)
  rw [FractionalIdeal.coe_mk0] at hx hbound
  rw [FractionalIdeal.mem_coeIdeal] at hx
  obtain ⟨a, ha, hax⟩ := hx
  rw [FractionalIdeal.coeIdeal_absNorm] at hbound
  have ha0 : a ≠ 0 := by
    intro h
    apply hx0
    rw [← hax, h]
    simp
  refine ⟨hbot, inferInstance, hcard, habs, hdiscr, hbnd, a, ha, ha0, ?_, ?_⟩
  · rw [← hax] at hbound
    simpa using hbound
  · exact (Ideal.span_singleton_le_iff_mem Δmin).mpr ha
