import Mathlib

theorem Conjectures.Bsd.DeltaMinCharpolyApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ Finite (NumberField.RingOfIntegers K ⧸ Δmin) ∧ Nat.card (NumberField.RingOfIntegers K ⧸ Δmin) = Δmin.absNorm ∧ ∀ a ∈ Δmin, ∃ p : Polynomial ℤ, p.Monic ∧ p.natDegree = Module.finrank ℤ (NumberField.RingOfIntegers K) ∧ 0 < p.natDegree ∧ Polynomial.aeval a p = 0 ∧ p.coeff 0 = (-1) ^ Module.finrank ℤ (NumberField.RingOfIntegers K) * Algebra.norm ℤ a ∧ p.coeff (Module.finrank ℤ (NumberField.RingOfIntegers K) - 1) = - Algebra.trace ℤ (NumberField.RingOfIntegers K) a ∧ (p.coeff 0 = 0 ↔ a = 0) ∧ IsIntegral ℤ a ∧ p.coeff (Module.finrank ℤ (NumberField.RingOfIntegers K)) = 1 ∧ (∀ i : ℕ, Module.finrank ℤ (NumberField.RingOfIntegers K) < i → p.coeff i = 0)) := by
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
  refine ⟨hbot, inferInstance, hcard, ?_⟩
  intro a ha
  set d : ℕ := Module.finrank ℤ (NumberField.RingOfIntegers K) with hd
  have hdpos : 0 < d := Module.finrank_pos
  have hchar0 : ∀ M : Matrix (Fin d) (Fin d) ℤ,
      M.charpoly.coeff 0 = (-1) ^ d * M.det := by
    intro M
    have heval : M.charpoly.coeff 0 = M.charpoly.eval 0 :=
      Polynomial.coeff_zero_eq_eval_zero _
    rw [heval]
    have heval2 : M.charpoly.eval 0 =
        (Polynomial.evalRingHom (0 : ℤ)) M.charmatrix.det := by
      rw [Matrix.charpoly]
      rfl
    rw [heval2, RingHom.map_det]
    have h1 : M.charmatrix.map (Polynomial.evalRingHom (0 : ℤ)) = -M := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Matrix.charmatrix]
      · simp [Matrix.charmatrix, h]
    have h2 : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix M.charmatrix =
        M.charmatrix.map (Polynomial.evalRingHom (0 : ℤ)) := rfl
    rw [h2, h1, Matrix.det_neg]
    simp only [Fintype.card_fin]
  set f : (NumberField.RingOfIntegers K) →ₗ[ℤ] (NumberField.RingOfIntegers K) := Algebra.lmul ℤ (NumberField.RingOfIntegers K) a with hf
  set p : Polynomial ℤ := LinearMap.charpoly f with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic f
  have hdeg : p.natDegree = d := LinearMap.charpoly_natDegree f
  have haeval : Polynomial.aeval a p = 0 := Algebra.aeval_self_charpoly_lmul a
  set b : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K) := Module.finBasis ℤ (NumberField.RingOfIntegers K) with hb
  have hpm : p = (LinearMap.toMatrix b b f).charpoly := by
    rw [hp, ← LinearMap.charpoly_toMatrix f b]
  have hcoeff0 : p.coeff 0 = (-1) ^ d * Algebra.norm ℤ a := by
    rw [hpm, hchar0, LinearMap.det_toMatrix, hf, ← Algebra.norm_apply]
  have hcoeff1 : p.coeff (d - 1) = - Algebra.trace ℤ (NumberField.RingOfIntegers K) a := by
    have hnext : p.coeff (d - 1) = p.nextCoeff := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg]; exact hdpos),
        hdeg]
    rw [hnext, hpm]
    have htr := Matrix.trace_eq_neg_charpoly_nextCoeff
      (LinearMap.toMatrix b b f)
    have htrace : Algebra.trace ℤ (NumberField.RingOfIntegers K) a =
        (LinearMap.toMatrix b b f).trace := by
      rw [Algebra.trace_apply, ← hf, LinearMap.trace_eq_matrix_trace ℤ b f]
    rw [htrace, htr, neg_neg]
  have hcoeff0zero : p.coeff 0 = 0 ↔ a = 0 := by
    rw [hcoeff0]
    constructor
    · intro h
      have hnorm : Algebra.norm ℤ a = 0 := by
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d (by norm_num))
      exact (Algebra.norm_eq_zero_iff).mp hnorm
    · intro h
      rw [h]
      simp only [Algebra.norm_zero, mul_zero]
  have hint : IsIntegral ℤ a := NumberField.RingOfIntegers.isIntegral a
  have hlead : p.coeff d = 1 := by
    rw [← hdeg]
    exact hmonic.coeff_natDegree
  have htail : ∀ i : ℕ, d < i → p.coeff i = 0 := by
    intro i hi
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hi)
  exact ⟨p, hmonic, hdeg, by rw [hdeg]; exact hdpos, haeval, hcoeff0,
    hcoeff1, hcoeff0zero, hint, hlead, htail⟩
