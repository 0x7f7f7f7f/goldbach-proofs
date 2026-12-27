import Mathlib

theorem Conjectures.Bsd.PortIdentityUpperShaRational : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point;
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], (∃! L : ℂ → ℂ, IsLFunction E L) ∧ ∀ L : ℂ → ℂ, IsLFunction E L → ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E = (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)) →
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
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point],
      (∃! L : ℂ → ℂ, IsLFunction E L) ∧
      (∀ L : ℂ → ℂ, IsLFunction E L → (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
        ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E = (a : Cardinal)) ∧
      (letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup ℚ =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure ℚ)).Point →+ (E.baseChange (AlgebraicClosure ℚ)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ] (E.baseChange (AlgebraicClosure ℚ)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace ℚ => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.adicCompletion ℚ) rep 1
    Finite S))) := by
  intro localFactor IsLFunction pointRank hId hUpper hSha E hE hFin
  obtain ⟨huniq, hex⟩ := hId E
  exact ⟨huniq, fun L hL => ⟨(hUpper E L hL).1, hex L hL⟩, hSha E⟩
