import Mathlib

theorem Conjectures.Bsd.PortRankShaOfIndependentUpperRational : (by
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
      fun E => Module.rank ℤ E.Point
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point],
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
    Finite S) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point] (L : ℂ → ℂ),
      IsLFunction E L →
      (∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E = (a : Cardinal)) ∧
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
    Finite S)) := by
  intro localFactor IsLFunction pointRank hInd hUp hSha E _hEll _hFin L hL
  obtain ⟨_hnz, a, ha, hle⟩ := hUp E L hL
  obtain ⟨P, hP⟩ := hInd E L hL a (le_of_eq ha.symm)
  have hli : LinearIndependent ℤ P := by
    rw [linearIndependent_iff]
    intro l hl
    have hsum : (∑ i, l i • P i) = 0 := by
      rw [← Finsupp.sum_fintype l (fun i c => c • P i) (fun i => by simp)]
      exact hl
    have hv := hP (fun i => l i) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by rw [hsum]; simp⟩)
    ext i
    exact congrFun hv i
  have hcard : (a : Cardinal) ≤ pointRank E := by
    have h := hli.cardinal_le_rank
    rw [Cardinal.mk_fin] at h
    exact h
  exact ⟨⟨a, ha, le_antisymm hle hcard⟩, hSha E⟩
