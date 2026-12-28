import Mathlib

theorem Conjectures.Bsd.PortIndependentOnehundredfourCoefficient : (by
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
      ((104 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin 104 → E.Point,
          (∀ v : Fin 104 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 104, v i = 0) ∧
          (∀ i : Fin 104, P i ≠ 0) ∧
          (∀ (i : Fin 104) (n : ℤ), IsOfFinAddOrder (n • P i) → n = 0) ∧
          (∀ v : Fin 104 → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0))) := by
  classical
  intro localFactor IsLFunction h E _ L hL h104
  obtain ⟨P, hP⟩ := h E L hL 104 h104
  have coord (i : Fin 104) (n : ℤ) (hn : IsOfFinAddOrder (n • P i)) : n = 0 := by
    have hz := hP (Pi.single i n) (by
      rw [Finset.sum_eq_single i]
      · simpa using hn
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp)
    simpa using congrFun hz i
  refine ⟨P, ?_, ?_, coord, hP⟩
  · intro v hv i
    exact congrFun (hP v (by rw [hv]; exact IsOfFinAddOrder.zero)) i
  · intro i hi
    exact one_ne_zero (coord i 1 (by rw [one_zsmul, hi]; exact IsOfFinAddOrder.zero))
