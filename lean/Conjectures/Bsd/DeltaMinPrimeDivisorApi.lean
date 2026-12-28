import Mathlib

theorem Conjectures.Bsd.DeltaMinPrimeDivisorApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; ({P : Ideal (NumberField.RingOfIntegers K) | P.IsPrime ∧ Δmin ≤ P}.Finite ∧ (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → Δmin ≤ P → P ≠ ⊥ ∧ 2 ≤ P.absNorm) ∧ ((∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → ¬ Δmin ≤ P) ↔ Δmin = ⊤) ∧ (Δmin ≠ ⊤ → ∃ P : Ideal (NumberField.RingOfIntegers K), P.IsMaximal ∧ Δmin ≤ P)) := by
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
  have hfin : {P : Ideal (NumberField.RingOfIntegers K) | P.IsPrime ∧ Δmin ≤ P}.Finite := by
    apply Set.Finite.subset ((Ideal.finite_factors hbot).image (fun v => v.asIdeal))
    intro P hP
    obtain ⟨hPprime, hle⟩ := hP
    have hPbot : P ≠ ⊥ := fun h => hbot (le_antisymm (h ▸ hle) bot_le)
    exact ⟨⟨P, hPprime, hPbot⟩, Ideal.dvd_iff_le.mpr hle, rfl⟩
  have hmax : Δmin ≠ ⊤ → ∃ P : Ideal (NumberField.RingOfIntegers K), P.IsMaximal ∧ Δmin ≤ P :=
    fun h => Ideal.exists_le_maximal Δmin h
  have hbound : ∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → Δmin ≤ P → P ≠ ⊥ ∧ 2 ≤ P.absNorm := by
    intro P hP hle
    have hPbot : P ≠ ⊥ := by
      intro h
      exact hbot (le_antisymm (h ▸ hle) bot_le)
    have hPne : P ≠ 0 := by simpa using hPbot
    have hpos : 0 < P.absNorm :=
      Nat.pos_of_ne_zero (fun h => hPne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
    have hne1 : P.absNorm ≠ 1 := by
      intro h
      have hmem : ((P.absNorm : NumberField.RingOfIntegers K)) ∈ P := Ideal.absNorm_mem P
      rw [h] at hmem
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using hmem) isUnit_one)
    exact ⟨hPbot, by omega⟩
  have hiff : (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → ¬ Δmin ≤ P) ↔ Δmin = ⊤ := by
    constructor
    · intro h
      by_contra htop
      obtain ⟨P, hPmax, hle⟩ := hmax htop
      exact h P hPmax.isPrime hle
    · intro h P hP hle
      exact hP.ne_top (le_antisymm le_top (h ▸ hle))
  exact ⟨hfin, hbound, hiff, hmax⟩
