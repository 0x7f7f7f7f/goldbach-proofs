import Mathlib

theorem Conjectures.Bsd.DeltaMinAbsNormEqOneTopGapApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; ((Δmin.absNorm = 1 ↔ Δmin = ⊤) ∧ ((Δmin.absNorm : ℝ) = 1 ↔ Δmin = ⊤) ∧ (Δmin = ⊤ ∨ 2 ≤ Δmin.absNorm) ∧ (Δmin ≠ ⊤ → (2 : ℝ) ≤ (Δmin.absNorm : ℝ))) := by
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
  have hiff : Δmin.absNorm = 1 ↔ Δmin = ⊤ := by
    constructor
    · intro h
      have hmem : ((Δmin.absNorm : NumberField.RingOfIntegers K)) ∈ Δmin :=
        Ideal.absNorm_mem Δmin
      rw [h] at hmem
      exact Ideal.eq_top_of_isUnit_mem Δmin (by simpa using hmem) isUnit_one
    · intro h
      rw [h]
      exact Ideal.absNorm_top
  refine ⟨hiff, ?_, ?_, ?_⟩
  · constructor
    · intro h
      apply hiff.mp
      exact_mod_cast h
    · intro h
      rw [hiff.mpr h]
      norm_num
  · by_cases htop : Δmin = ⊤
    · exact Or.inl htop
    · right
      have h1 : Δmin.absNorm ≠ 1 := fun h => htop (hiff.mp h)
      omega
  · intro htop
    have h2 : 2 ≤ Δmin.absNorm := by
      have h1 : Δmin.absNorm ≠ 1 := fun h => htop (hiff.mp h)
      omega
    exact_mod_cast h2
