import Mathlib

theorem Conjectures.Bsd.PortIndependentOnehundredthirtynineCoefficient : (by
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
      ((139 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 139 → E.Point,
          (∀ v : Fin 139 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 139, v i = 0) ∧
          (∀ i : Fin 139, P i ≠ 0) ∧
          (∀ (i : Fin 139) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 139 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  classical
  intro lf il h E hE L hL hN
  obtain ⟨P, hP⟩ := h E L hL 139 hN
  have key (i : Fin 139) (n : ℤ) (hz : IsOfFinAddOrder (n • P i)) : n = 0 := by
    have hv := hP (Pi.single i n) (by
      rw [Finset.sum_eq_single i]
      · simpa using hz
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp)
    simpa using congrFun hv i
  refine ⟨P, ?_, ?_, key, hP⟩
  · intro v hv i
    have h0 : IsOfFinAddOrder ((∑ i, v i • P i)) := by
      rw [hv]; exact IsOfFinAddOrder.zero
    exact congrFun (hP v h0) i
  · intro i hi
    exact one_ne_zero (key i 1 (by simp [hi]))
