import Mathlib

theorem Conjectures.Bsd.PortCertifiedLeadingNumberField : by
  classical
  exact
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) → (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s)) → (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∀ L : ℂ → ℂ, Meromorphic L →
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) → (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
    let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
    let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
    let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
      ∏ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹
    let factor := fun (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (F : Type _) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R) =>
      let U : Set (W.baseChange F).toProjective.Point :=
        {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}
      Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) U)
    let T := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      factor ↥(v.adicCompletionIntegers K) (v.adicCompletion K)
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel (v.adicCompletionIntegers K)).toProjective
    ∀ L : ℂ → ℂ, Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
      Finite S →
      meromorphicTrailingCoeffAt L 1 =
        ((Ω * reg * Nat.card S * T / (Real.sqrt |(NumberField.discr K : ℝ)| *
          (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)) → (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ (∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).toAffine.LSeries s) ∧ meromorphicOrderAt L 1 = (r a : WithTop ℤ)) ∧ ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
    let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
    let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
    let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
      ∏ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹
    let factor := fun (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (F : Type _) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R) =>
      let U : Set (W.baseChange F).toProjective.Point :=
        {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}
      Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) U)
    let T := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      factor ↥(v.adicCompletionIntegers K) (v.adicCompletion K)
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel (v.adicCompletionIntegers K)).toProjective
    Finite S → ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
      meromorphicTrailingCoeffAt L 1 =
        ((Ω * reg * Nat.card S * T / (Real.sqrt |(NumberField.discr K : ℝ)| *
          (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)) := by
  intro hc hl ho hlead
  obtain ⟨r, hrcomp, hr⟩ := hc
  refine ⟨r, hrcomp, ?_, ?_⟩
  · intro a
    obtain ⟨hnon, hell⟩ := hr a
    refine ⟨hnon, ?_⟩
    intro h
    obtain ⟨hfin, L0, hL0diff, hL0agree, hL0ord⟩ := hell
    obtain ⟨L, hLmer, hLagree⟩ := hl ℚ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine
    have hord := ho ℚ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine L hLmer hLagree
    refine ⟨hfin, L, hLmer, hLagree, ?_⟩
    rw [hord, hfin]
    congr!
  · intro K _ _ _ E _ _
    refine fun hS => ?_
    obtain ⟨L, hLmer, hLagree⟩ := hl K E
    have hord := ho K E L hLmer hLagree
    have hord2 : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
      rw [hord]
      congr!
    refine ⟨L, hLmer, hLagree, hord2, ?_⟩
    exact hlead K E L hLmer hLagree hord2 hS
