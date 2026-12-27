import Mathlib
open scoped Classical

theorem Conjectures.Bsd.OmegaNonnegApi : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal := fun v => Classical.propDecidable _; 0 < (|(Algebra.norm ℚ E.Δ : ℝ)| / (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm) ^ (1 / 12 : ℝ) ∧ 0 ≤ ∏ v : NumberField.InfinitePlace K, (if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) ∧ 0 ≤ (|(Algebra.norm ℚ E.Δ : ℝ)| / (finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat).absNorm) ^ (1 / 12 : ℝ) * ∏ v : NumberField.InfinitePlace K, (if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) := by
  intro K _ _ _ E _
  have hfinprod : ∀ (R ι : Type) [CommRing R] [IsDomain R] (f : ι → Ideal R),
      (∀ i, f i ≠ 0) → finprod f ≠ 0 := by
    intro R ι _ _ f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hΔmin : 0 < (finprod fun v : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K) => v.asIdeal ^
      (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal
        (v.adicCompletionIntegers K)).valuation (v.adicCompletion K)
        ((E.baseChange (v.adicCompletion K)).minimal
          (v.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
    apply Nat.pos_of_ne_zero
    have hne : (finprod fun v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K) => v.asIdeal ^
        (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal
          (v.adicCompletionIntegers K)).valuation (v.adicCompletion K)
          ((E.baseChange (v.adicCompletion K)).minimal
            (v.adicCompletionIntegers K)).Δ)).toNat) ≠ 0 := by
      apply hfinprod
      intro v
      apply pow_ne_zero
      simpa using v.ne_bot
    exact fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h)
  have hΔ : E.Δ ≠ 0 := WeierstrassCurve.IsElliptic.isUnit.ne_zero
  have hnorm : Algebra.norm ℚ E.Δ ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hΔ
  have hpre : 0 < (|(Algebra.norm ℚ E.Δ : ℝ)| / (finprod fun v :
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal
        (v.adicCompletionIntegers K)).valuation (v.adicCompletion K)
        ((E.baseChange (v.adicCompletion K)).minimal
          (v.adicCompletionIntegers K)).Δ)).toNat).absNorm) ^ (1 / 12 : ℝ) := by
    apply Real.rpow_pos_of_pos
    apply div_pos
    · exact abs_pos.mpr (by exact_mod_cast hnorm)
    · exact_mod_cast hΔmin
  have hfactor : ∀ v : NumberField.InfinitePlace K,
      0 ≤ (if hv : v.IsReal then
        2 * ∫ x : ℝ, (Real.sqrt
          ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) := by
    intro v
    by_cases hv : v.IsReal
    · rw [dif_pos hv]
      apply mul_nonneg (by norm_num)
      apply MeasureTheory.integral_nonneg
      intro x
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · rw [dif_neg hv]
      apply mul_nonneg (by norm_num)
      apply MeasureTheory.integral_nonneg
      intro x
      exact inv_nonneg.mpr (norm_nonneg _)
  have hprod : 0 ≤ ∏ v : NumberField.InfinitePlace K,
      (if hv : v.IsReal then
        2 * ∫ x : ℝ, (Real.sqrt
          ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) :=
    Finset.prod_nonneg (fun v _ => hfactor v)
  exact ⟨hpre, hprod, mul_nonneg hpre.le hprod⟩
