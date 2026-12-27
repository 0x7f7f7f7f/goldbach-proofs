import Mathlib
open scoped Classical

-- Adapted from google-deepmind/formal-conjectures d3dbc6f0a6 (Apache-2.0):
-- LocalEulerDenominator.lean and Millennium/BSD.lean order_eq_of_finite_euler_correction.

theorem Conjectures.Bsd.FiniteEulerCorrectionOrderApi : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (f g : ℂ → ℂ), (∀ p ∈ S, Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) → Filter.EventuallyEq (nhdsWithin (1 : ℂ) {1}ᶜ) g (fun s => (∏ p ∈ S, ((W.baseChange (p.adicCompletion K)).localPolynomial (p.adicCompletionIntegers K)).eval₂ (Int.castRingHom ℂ) (Complex.exp (-(s * Complex.log (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) : ℂ))))) * f s) → meromorphicOrderAt g 1 = meromorphicOrderAt f 1 := by
  intro K _ _ W S f g hfinite h
  have hanalytic : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (V : WeierstrassCurve L)
      (s : ℂ), AnalyticAt ℂ (fun t => (V.localPolynomial R).eval₂ (Int.castRingHom ℂ)
        (Complex.exp (-(t * Complex.log (Nat.card (IsLocalRing.ResidueField R) : ℂ))))) s := by
    intro R _ _ _ L _ _ _ V s
    classical
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp <;> fun_prop
  have hne : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (V : WeierstrassCurve L)
      [Finite (IsLocalRing.ResidueField R)],
      (V.localPolynomial R).eval₂ (Int.castRingHom ℂ)
        (Complex.exp (-((1 : ℂ) * Complex.log (Nat.card (IsLocalRing.ResidueField R) : ℂ)))) ≠ 0 := by
    intro R _ _ _ L _ _ _ V _
    classical
    let q := Nat.card (IsLocalRing.ResidueField R)
    let := Fintype.ofFinite (IsLocalRing.ResidueField R)
    have hq : 1 < q := by
      simpa [q, Nat.card_eq_fintype_card] using
        (Fintype.one_lt_card : 1 < Fintype.card (IsLocalRing.ResidueField R))
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast (show q ≠ 1 by omega)
    have hqadd : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
    have hexp : Complex.exp (-(1 * Complex.log (q : ℂ))) = (q : ℂ)⁻¹ := by
      rw [one_mul, Complex.exp_neg, Complex.exp_log hq0]
    let V' := (V.minimal R).reduction R
    let : Finite V'.toAffine.Point := Finite.of_injective
      (fun P : V'.toAffine.Point =>
        match P with
        | .zero => (none : Option (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
        | .some x y _ => some (x, y))
      (by intro P Q; cases P <;> cases Q <;> simp_all)
    have hN : (Nat.card V'.toAffine.Point : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := V'.toAffine.Point)).ne'
    unfold WeierstrassCurve.localPolynomial
    change Polynomial.eval₂ (Int.castRingHom ℂ)
      (Complex.exp (-(1 * Complex.log (q : ℂ)))) _ ≠ 0
    rw [hexp]
    split_ifs
    · have he : 1 - ((q : ℂ) + 1 - Nat.card V'.toAffine.Point) * (q : ℂ)⁻¹ +
            (q : ℂ) * ((q : ℂ)⁻¹) ^ 2 = (Nat.card V'.toAffine.Point : ℂ) / q := by
        field_simp
        ring
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_mul, Polynomial.eval₂_natCast, Polynomial.eval₂_X,
        Polynomial.eval₂_pow, map_sub, map_add, map_one, map_natCast]
      change 1 - ((q : ℂ) + 1 - Nat.card V'.toAffine.Point) * (q : ℂ)⁻¹ +
        (q : ℂ) * ((q : ℂ)⁻¹) ^ 2 ≠ 0
      rw [he]
      exact div_ne_zero hN hq0
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X, map_one]
      rw [sub_ne_zero]
      intro hc
      exact hq1 (inv_eq_one.mp hc.symm)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, map_one]
      intro hc
      apply hqadd
      have h3 : (q : ℂ) + 1 = ((1 : ℂ) + (q : ℂ)⁻¹) * (q : ℂ) := by
        field_simp
      rw [h3, hc]
      simp
    · simp
  rw [meromorphicOrderAt_congr h]
  apply meromorphicOrderAt_mul_of_ne_zero
  · exact S.analyticAt_fun_prod fun p _ =>
      hanalytic (p.adicCompletionIntegers K) (p.adicCompletion K) (W.baseChange (p.adicCompletion K)) 1
  · refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    letI := hfinite p hp
    exact hne (p.adicCompletionIntegers K) (p.adicCompletion K) (W.baseChange (p.adicCompletion K))
