import Mathlib

theorem Conjectures.Bsd.PortIndependentFourteenPointwise : (by
  classical
  exact
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((14 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 14 → E.Point,
          (∀ v : Fin 14 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
          (∀ v : Fin 14 → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧
          (∀ v : Fin 14 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → ∀ i : Fin 14, v i = 0) ∧
          ∀ i : Fin 14, P i ≠ 0)) := by
  intro h
  dsimp only
  intro E _ L hL hord
  obtain ⟨P, hP⟩ := h E L hL 14 hord
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro v hv
    apply hP
    rw [hv]
    simp
  · intro v hv i
    have hv0 := hP v hv
    rw [hv0]
    rfl
  · intro i hi
    have hfin : IsOfFinAddOrder (∑ j, (Pi.single i (1 : ℤ) : Fin 14 → ℤ) j • P j) := by
      rw [Fintype.sum_single_smul, hi]
      simp
    have hv0 := hP (Pi.single i (1 : ℤ) : Fin 14 → ℤ) hfin
    have h2 := congrFun hv0 i
    simp at h2
