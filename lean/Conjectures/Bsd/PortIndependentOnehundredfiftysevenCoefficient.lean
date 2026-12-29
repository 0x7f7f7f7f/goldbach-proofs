import Mathlib

theorem Conjectures.Bsd.PortIndependentOnehundredfiftysevenCoefficient : (by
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
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ((157 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 157 → E.Point,
          (∀ v : Fin 157 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 157, v i = 0) ∧
          (∀ i : Fin 157, P i ≠ 0) ∧
          (∀ (i : Fin 157) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 157 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  classical
  intro lf IsL h E hE L hL h157
  obtain ⟨P, hP⟩ := h E L hL 157 h157
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · intro v hv i
    exact congrFun (hP v (by rw [hv]; exact IsOfFinAddOrder.zero)) i
  · intro i hPi
    let v : Fin 157 → ℤ := fun k => if k = i then 1 else 0
    have hsum : (∑ k, v k • P k) = 0 := by
      rw [Finset.sum_eq_single i]
      · simp [v, hPi]
      · intro b _ hbi
        simp [v, hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hv0 : v = 0 := hP v (by rw [hsum]; exact IsOfFinAddOrder.zero)
    have hvi : v i = 0 := by rw [hv0]; simp
    simp [v] at hvi
  · intro i m hm
    let v : Fin 157 → ℤ := fun k => if k = i then m else 0
    have hsum : (∑ k, v k • P k) = m • P i := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro b _ hbi
        simp [v, hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hv0 : v = 0 := hP v (by rw [hsum]; exact hm)
    have hvi : v i = 0 := by rw [hv0]; simp
    simpa [v] using hvi
