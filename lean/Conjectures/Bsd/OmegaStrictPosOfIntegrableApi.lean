import Mathlib

theorem Conjectures.Bsd.OmegaStrictPosOfIntegrableApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal := fun v => Classical.propDecidable _; (∀ v : NumberField.InfinitePlace K, if hv : v.IsReal then MeasureTheory.Integrable (fun x : ℝ => (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹) else MeasureTheory.Integrable (fun x : ℂ => ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹)) → let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) * ∏ v : NumberField.InfinitePlace K, if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹; (∀ v : NumberField.InfinitePlace K, 0 < if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) ∧ 0 < ∏ v : NumberField.InfinitePlace K, (if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) ∧ 0 < Ω := by
  intro K _ _ _ E _ hint
  have hreal : ∀ W : WeierstrassCurve.Affine ℝ,
      MeasureTheory.Integrable (fun x : ℝ => (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹) →
      0 < ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by
    intro W hi
    have hnn : ∀ x : ℝ, 0 ≤ (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ :=
      fun x => inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_of_all _ hnn) hi]
    set a : ℝ := |W.b₂| + |2 * W.b₄| + |W.b₆| + 1 with ha
    have hsub : Set.Ici a ⊆ Function.support
        (fun x : ℝ => (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹) := by
      intro x hx
      have hxa : a ≤ x := hx
      have hS : 0 ≤ |W.b₂| + |2 * W.b₄| + |W.b₆| := by positivity
      have hx1 : 1 ≤ x := by rw [ha] at hxa; linarith
      have hx0 : 0 < x := by linarith
      have hlt : |W.b₂| + |2 * W.b₄| + |W.b₆| < 4 * x := by
        rw [ha] at hxa; linarith
      have heval : W.Ψ₂Sq.eval x
          = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
        simp [WeierstrassCurve.Ψ₂Sq]
      have h1 : -|W.b₂| * x ^ 2 ≤ W.b₂ * x ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_abs_le W.b₂) (by positivity)
      have h2 : -|2 * W.b₄| * x ^ 2 ≤ 2 * W.b₄ * x := by
        have h2a : -|2 * W.b₄| * x ≤ 2 * W.b₄ * x :=
          mul_le_mul_of_nonneg_right (neg_abs_le (2 * W.b₄)) hx0.le
        have h2b : |2 * W.b₄| * x ≤ |2 * W.b₄| * x ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          nlinarith
        linarith
      have h3 : -|W.b₆| * x ^ 2 ≤ W.b₆ := by
        have h3a : |W.b₆| ≤ |W.b₆| * x ^ 2 := by
          nth_rewrite 1 [← mul_one |W.b₆|]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          nlinarith
        linarith [neg_abs_le W.b₆]
      have h4 : (|W.b₂| + |2 * W.b₄| + |W.b₆|) * x ^ 2 < 4 * x ^ 3 := by
        have h4a := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < x ^ 2 by positivity)
        nlinarith [h4a]
      have hpos : 0 < W.Ψ₂Sq.eval x := by
        rw [heval]
        nlinarith [h1, h2, h3, h4]
      exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    calc (0 : ENNReal) < MeasureTheory.volume (Set.Ici a) := by simp
      _ ≤ MeasureTheory.volume (Function.support
          (fun x : ℝ => (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹)) :=
        MeasureTheory.measure_mono hsub
  have hcomplex : ∀ W : WeierstrassCurve.Affine ℂ,
      MeasureTheory.Integrable (fun x : ℂ => ‖W.Ψ₂Sq.eval x‖⁻¹) →
      0 < ∫ x : ℂ, ‖W.Ψ₂Sq.eval x‖⁻¹ := by
    intro W hi
    have hnn : ∀ x : ℂ, 0 ≤ ‖W.Ψ₂Sq.eval x‖⁻¹ :=
      fun x => inv_nonneg.mpr (norm_nonneg _)
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_of_all _ hnn) hi]
    have hpne : W.Ψ₂Sq ≠ 0 := by
      intro h
      have hc : W.Ψ₂Sq.coeff 3 = 4 := by simp [WeierstrassCurve.Ψ₂Sq]
      rw [h] at hc
      simp at hc
    have hfin : Set.Finite {z : ℂ | W.Ψ₂Sq.eval z = 0} :=
      Polynomial.finite_setOfPred_isRoot hpne
    have hcompl : (Function.support (fun x : ℂ => ‖W.Ψ₂Sq.eval x‖⁻¹))ᶜ
        ⊆ {z : ℂ | W.Ψ₂Sq.eval z = 0} := by
      intro z hz
      simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hz
      have : ‖W.Ψ₂Sq.eval z‖ = 0 := by
        by_contra hne
        exact inv_ne_zero hne hz
      exact norm_eq_zero.mp this
    have hc0 : MeasureTheory.volume
        (Function.support (fun x : ℂ => ‖W.Ψ₂Sq.eval x‖⁻¹))ᶜ = 0 :=
      MeasureTheory.measure_mono_null hcompl (hfin.measure_zero MeasureTheory.volume)
    by_contra hle
    push_neg at hle
    have hs0 : MeasureTheory.volume
        (Function.support (fun x : ℂ => ‖W.Ψ₂Sq.eval x‖⁻¹)) = 0 :=
      le_antisymm hle bot_le
    have huniv : MeasureTheory.volume (Set.univ : Set ℂ) = 0 := by
      rw [← Set.union_compl_self
        (Function.support (fun x : ℂ => ‖W.Ψ₂Sq.eval x‖⁻¹))]
      exact MeasureTheory.measure_union_null hs0 hc0
    simp at huniv
  letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal :=
    fun v => Classical.propDecidable _
  have hfactor : ∀ v : NumberField.InfinitePlace K, 0 <
      if hv : v.IsReal then
        2 * ∫ x : ℝ, (Real.sqrt ((E.map
          (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
      else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹ := by
    intro v
    by_cases hv : v.IsReal
    · rw [dif_pos hv]
      have hi := hint v
      rw [dif_pos hv] at hi
      exact mul_pos (by norm_num) (hreal _ hi)
    · rw [dif_neg hv]
      have hi := hint v
      rw [dif_neg hv] at hi
      exact mul_pos (by norm_num) (hcomplex _ hi)
  have hprod : 0 < ∏ v : NumberField.InfinitePlace K,
      (if hv : v.IsReal then
        2 * ∫ x : ℝ, (Real.sqrt ((E.map
          (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
      else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) :=
    Finset.prod_pos fun v _ => hfactor v
  have hΔmin : (finprod fun v : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log
        ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
          (v.adicCompletion K)
          ((E.baseChange (v.adicCompletion K)).minimal
            (v.adicCompletionIntegers K)).Δ)).toNat) ≠ ⊥ := by
    have hne : ∀ v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K), v.asIdeal ^ (-WithZero.log
          ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
            (v.adicCompletion K)
            ((E.baseChange (v.adicCompletion K)).minimal
              (v.adicCompletionIntegers K)).Δ)).toNat ≠ ⊥ := by
      intro v
      rw [← Ideal.zero_eq_bot]
      exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)
    by_cases hsupp : (Function.mulSupport fun v :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        v.asIdeal ^ (-WithZero.log
          ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
            (v.adicCompletion K)
            ((E.baseChange (v.adicCompletion K)).minimal
              (v.adicCompletionIntegers K)).Δ)).toNat).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset _
        (s := hsupp.toFinset) hsupp.coe_toFinset.symm.subset]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => hne v
    · rw [finprod_of_infinite_mulSupport hsupp]
      exact one_ne_zero
  haveI : Finite (NumberField.RingOfIntegers K ⧸
      (finprod fun v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log
          ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
            (v.adicCompletion K)
            ((E.baseChange (v.adicCompletion K)).minimal
              (v.adicCompletionIntegers K)).Δ)).toNat)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hΔmin
  have habs : 0 < (finprod fun v : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log
        ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
          (v.adicCompletion K)
          ((E.baseChange (v.adicCompletion K)).minimal
            (v.adicCompletionIntegers K)).Δ)).toNat).absNorm := by
    rw [Ideal.absNorm_apply]
    unfold Submodule.cardQuot
    haveI : Finite (NumberField.RingOfIntegers K ⧸ Submodule.toAddSubgroup
        (finprod fun v : IsDedekindDomain.HeightOneSpectrum
          (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log
            ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
              (v.adicCompletion K)
              ((E.baseChange (v.adicCompletion K)).minimal
                (v.adicCompletionIntegers K)).Δ)).toNat)) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ hΔmin
    exact Nat.card_pos
  have hΔ : E.Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit).ne_zero
  have hnorm : Algebra.norm ℚ E.Δ ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff]
    exact hΔ
  have hpref : 0 < (|(Algebra.norm ℚ E.Δ : ℝ)| /
      ((finprod fun v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log
          ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
            (v.adicCompletion K)
            ((E.baseChange (v.adicCompletion K)).minimal
              (v.adicCompletionIntegers K)).Δ)).toNat).absNorm : ℝ)) ^
      (1 / 12 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos
      (abs_pos.mpr (by exact_mod_cast hnorm))
      (by exact_mod_cast habs)) _
  refine ⟨hfactor, hprod, ?_⟩
  exact mul_pos hpref hprod
