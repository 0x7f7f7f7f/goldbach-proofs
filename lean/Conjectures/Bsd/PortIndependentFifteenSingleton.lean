import Mathlib

theorem Conjectures.Bsd.PortIndependentFifteenSingleton : (by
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
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((15 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 15 → E.Point,
          (∀ v : Fin 15 → ℤ, (∑ i, v i • P i) = 0 → v = 0) ∧
          (∀ i : Fin 15, P i ≠ 0) ∧
          (∀ (i : Fin 15) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 15 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  classical
  intro _lf _isL _pr h E _inst L hL hord
  obtain ⟨P, hP⟩ := h E L hL 15 hord
  have hsum : ∀ (i : Fin 15) (n : ℤ),
      (∑ k, (Pi.single i n : Fin 15 → ℤ) k • P k) = n • P i := by
    intro i n
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]
      simp
    · intro hi
      simp at hi
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · intro v hv
    exact hP v (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, by norm_num, by rw [hv]; simp⟩)
  · intro i hi
    have h1 := hP (Pi.single i (1 : ℤ) : Fin 15 → ℤ)
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, by norm_num, by rw [hsum i 1, hi]; simp⟩)
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    simp at h2
  · intro i n hn
    have h1 := hP (Pi.single i n : Fin 15 → ℤ) (by rwa [hsum i n])
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    simpa using h2
