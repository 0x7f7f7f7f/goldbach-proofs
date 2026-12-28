import Mathlib

theorem Conjectures.Bsd.PortCertifiedWeakNumberFieldShaRational : (by
  classical
  exact (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) →
    (∀ (K : Type) [Field K] [NumberField K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point) →
    (let K := ℚ
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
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
    Finite S) →
    (let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∃ r : A → ℕ, Computable r ∧ ∀ a : A, (¬ (W a).IsElliptic → r a = 0) ∧ ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point ∧ (∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)) ∧ (∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).toAffine.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ (W a).toAffine.Point) ∧ ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point], E = (W a).toAffine →
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup ℚ =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure ℚ)).Point →+ (E.baseChange (AlgebraicClosure ℚ)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ] (E.baseChange (AlgebraicClosure ℚ)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace ℚ => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.adicCompletion ℚ) rep 1
    Finite S)) := by
  intro hCert hWeak hSha A W
  obtain ⟨r, hrcomp, hr⟩ := hCert
  refine ⟨r, hrcomp, fun a => ⟨(hr a).1, ?_⟩⟩
  intro h
  haveI : (W a).toAffine.IsElliptic := h
  obtain ⟨hfin, L, hLdiff, hLser, hLord⟩ := (hr a).2
  obtain ⟨L', hL'mero, hL'ser, hL'ord⟩ := hWeak ℚ (W a).toAffine
  have hL'ord2 : meromorphicOrderAt L' 1 = Module.finrank ℤ (W a).toAffine.Point := by
    rw [hL'ord]
    congr!
  refine ⟨hfin, ⟨L, hLdiff, hLser, hLord⟩, ⟨L', hL'mero, hL'ser, hL'ord2⟩, ?_⟩
  intro E _ _ _hE
  exact hSha E
